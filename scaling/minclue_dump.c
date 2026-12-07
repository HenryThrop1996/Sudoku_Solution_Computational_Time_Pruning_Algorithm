// Minimum-clue search for box shape M x NB (side N = M*NB <= 6) by hitting-set enumeration.
// usage: minclue M NB k mode repsfile [nodecap]
//   mode: 0 = naive (every k-subset of cells, one solver call each)
//         1 = hitting sets, no dead-clue rule      2 = + dead clues      3 = + disjoint-packing bound
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int M, NB, N, NC, K, MODE;
static int g[64], rowOf[64], colOf[64], boxOf[64];
static u64 ALL;
static unsigned long long nodes, solves, found, nodecap = 0; static int aborted;
static u64 firstFound;

// ---- solver: is there a completion of the clue cells that differs from g? (fills alt)
static int val[64], rowU[8], colU[8], boxU[8], alt[64];
static int search(int differs, int left) {
  if (!left) { if (differs) { memcpy(alt, val, sizeof(int) * NC); return 1; } return 0; }
  int best = -1, bestn = 99, bestc = 0;
  for (int i = 0; i < NC; i++) if (val[i] < 0) {
    int c = ~(rowU[rowOf[i]] | colU[colOf[i]] | boxU[boxOf[i]]) & ((1 << N) - 1);
    int n = __builtin_popcount(c);
    if (!n) return 0;
    if (n < bestn) { bestn = n; best = i; bestc = c; if (n == 1) break; }
  }
  for (int v = 0; v < N; v++) if (bestc >> v & 1) {
    val[best] = v; rowU[rowOf[best]] |= 1 << v; colU[colOf[best]] |= 1 << v; boxU[boxOf[best]] |= 1 << v;
    int r = search(differs || v != g[best], left - 1);
    val[best] = -1; rowU[rowOf[best]] ^= 1 << v; colU[colOf[best]] ^= 1 << v; boxU[boxOf[best]] ^= 1 << v;
    if (r) return 1;
  }
  return 0;
}
static int find_alt(u64 clues) {
  memset(rowU, 0, sizeof rowU); memset(colU, 0, sizeof colU); memset(boxU, 0, sizeof boxU);
  int left = 0;
  for (int i = 0; i < NC; i++) {
    if (clues >> i & 1) { val[i] = g[i]; rowU[rowOf[i]] |= 1 << g[i]; colU[colOf[i]] |= 1 << g[i]; boxU[boxOf[i]] |= 1 << g[i]; }
    else { val[i] = -1; left++; }
  }
  return search(0, left);
}
static u64 diffmask(void) { u64 d = 0; for (int i = 0; i < NC; i++) if (alt[i] != g[i]) d |= 1ULL << i; return d; }
// shrink an unavoidable set to a minimal one
static u64 minimize(u64 D) {
  for (;;) {
    int shrunk = 0;
    for (int i = 0; i < NC && !shrunk; i++) if (D >> i & 1) {
      if (find_alt(ALL & ~(D & ~(1ULL << i)))) { D = diffmask(); shrunk = 1; }
    }
    if (!shrunk) return D;
  }
}
// ---- pool of unavoidable sets
#define POOLMAX 4000000
static u64 *pool; static int npool;
static void add_pool(u64 U) { for (int i = 0; i < npool; i++) if (pool[i] == U) return; if (npool < POOLMAX) pool[npool++] = U; }
static int cmp_size(const void *a, const void *b) { return __builtin_popcountll(*(u64 *)a) - __builtin_popcountll(*(u64 *)b); }
static void seed_pool(void) {
  npool = 0;
  for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) {       // cells of two symbols
    u64 D = 0; for (int i = 0; i < NC; i++) if (g[i] == a || g[i] == b) D |= 1ULL << i;
    // peel off every minimal set inside D that we can reach
    u64 rest = D;
    while (rest && find_alt(ALL & ~rest)) { u64 U = minimize(diffmask()); add_pool(U); rest &= ~U; }
  }
  for (int r1 = 0; r1 < N; r1++) for (int r2 = r1 + 1; r2 < N; r2++) if (r1 / M == r2 / M) {   // two rows of a band
    u64 D = 0; for (int i = 0; i < NC; i++) if (rowOf[i] == r1 || rowOf[i] == r2) D |= 1ULL << i;
    u64 rest = D; while (rest && find_alt(ALL & ~rest)) { u64 U = minimize(diffmask()); add_pool(U); rest &= ~U; }
  }
  for (int c1 = 0; c1 < N; c1++) for (int c2 = c1 + 1; c2 < N; c2++) if (c1 / NB == c2 / NB) { // two columns of a stack
    u64 D = 0; for (int i = 0; i < NC; i++) if (colOf[i] == c1 || colOf[i] == c2) D |= 1ULL << i;
    u64 rest = D; while (rest && find_alt(ALL & ~rest)) { u64 U = minimize(diffmask()); add_pool(U); rest &= ~U; }
  }
  qsort(pool, npool, sizeof(u64), cmp_size);
}
// ---- hitting-set enumeration
static void dfs(u64 clues, u64 dead, int depth) {
  if (aborted) return;
  nodes++; if (nodecap && nodes > nodecap) { aborted = 1; return; }
  int best = -1, bestn = 99, cnt = 0; u64 used = 0;
  for (int i = 0; i < npool; i++) {
    u64 U = pool[i]; if (U & clues) continue;
    u64 L = U & ~dead; if (!L) return;                 // an unhit set with no live cell: dead end
    int n = __builtin_popcountll(L); if (n < bestn) { bestn = n; best = i; }
    if (MODE >= 3 && !(L & used)) { used |= L; cnt++; }
  }
  u64 L;
  if (best < 0) {                                       // every known set is hit: ask the solver
    solves++;
    if (!find_alt(clues)) { if (!found) firstFound = clues; found++; if (getenv("DUMP")) { for (int i = 0; i < NC; i++) fputc(clues >> i & 1 ? (char)(49 + g[i]) : (char)46, stderr); fputc(10, stderr); } return; }
    u64 U = minimize(diffmask()); add_pool(U);          // a new unavoidable set, disjoint from the clues
    L = U & ~dead; if (!L) return;
  } else {
    if (MODE >= 3 && depth + cnt > K) return;           // more disjoint unhit sets than clues left
    L = pool[best] & ~dead;
  }
  if (depth == K) return;
  while (L) {
    u64 x = L & -L; L ^= x;
    dfs(clues | x, dead, depth + 1);
    if (MODE >= 2) dead |= x;                           // dead clue: later siblings never use x
  }
}
int main(int argc, char **argv) {
  M = atoi(argv[1]); NB = atoi(argv[2]); K = atoi(argv[3]); MODE = atoi(argv[4]);
  if (argc > 6) nodecap = strtoull(argv[6], 0, 10);
  N = M * NB; NC = N * N; ALL = NC == 64 ? ~0ULL : (1ULL << NC) - 1;
  for (int i = 0; i < NC; i++) { rowOf[i] = i / N; colOf[i] = i % N; boxOf[i] = (rowOf[i] / M) * M + colOf[i] / NB; }
  pool = malloc(sizeof(u64) * POOLMAX);
  FILE *f = fopen(argv[5], "r"); char line[256]; int gi = 0;
  unsigned long long tn = 0, ts = 0, tf = 0; int gridsWith = 0, nab = 0;
  while (fgets(line, sizeof line, f)) {
    if ((int)strlen(line) < NC) continue;
    for (int i = 0; i < NC; i++) g[i] = line[i] - '0';
    nodes = solves = found = 0; aborted = 0;
    if (MODE == 0) {
      u64 s = (1ULL << K) - 1;
      while (s < (1ULL << NC)) {
        solves++; if (!find_alt(s)) { if (!found) firstFound = s; found++; }
        u64 c = s & -s, r = s + c; s = (((r ^ s) >> 2) / c) | r;   // next k-subset
      }
      nodes = solves;
    } else { seed_pool(); int seeded = npool; dfs(0, 0, 0);
      printf("grid %2d: seeded %4d sets, pool %6d, nodes %12llu, solver calls %10llu, unique puzzles %8llu%s", gi, seeded, npool, nodes, solves, found, aborted ? " [capped]" : ""); }
    if (MODE == 0) printf("grid %2d: subsets %12llu, unique puzzles %8llu", gi, solves, found);
    if (found) { printf("  e.g. "); for (int i = 0; i < NC; i++) putchar(firstFound >> i & 1 ? '0' + g[i] : '.'); gridsWith++; }
    printf("\n"); fflush(stdout);
    tn += nodes; ts += solves; tf += found; nab += aborted; gi++;
  }
  printf("TOTAL M=%d NB=%d k=%d mode=%d: grids %d, nodes %llu, solver calls %llu, unique puzzles %llu, grids with a puzzle %d, capped %d\n", M, NB, K, MODE, gi, tn, ts, tf, gridsWith, nab);
  return 0;
}
