// Scaling benchmark for the minclue solver, generalised from 6x6 to any box shape M x NB with side N = M*NB <= 128.
// The search is the same algorithm as `search` in ../minclue/minclue.c: at every node scan all cells, take the
// empty cell with the fewest candidates (stop at the first cell with exactly one), try its candidates in order.
// usage: bench M NB seed [forcedBudgetSec] [minimiseBudgetSec] [capSec]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef unsigned __int128 u128;
static int M, NB, N, NC;
static int *sol, *rowOf, *colOf, *boxOf, *val;
static u128 rowU[128], colU[128], boxU[128], FULL;
static uint64_t rng = 88172645463325252ULL;
static uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
static inline int pc(u128 x) { return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64)); }
static inline int low(u128 x) { uint64_t lo = (uint64_t)x; return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((uint64_t)(x >> 64)); }
static inline u128 bit(int v) { return (u128)1 << v; }

// ---------- the baseline solver ----------
static unsigned long long nodes, branchNodes, deadEnds; static int nsol, limit, aborted; static double t0, tcap, tFirst;
static void search(int left) {
  if (aborted) return;
  nodes++;
  if ((nodes & 255) == 0 && now() - t0 > tcap) { aborted = 1; return; }
  if (!left) { nsol++; if (nsol == 1) tFirst = now() - t0; return; }
  int best = -1, bestn = 999; u128 bestc = 0;
  for (int i = 0; i < NC; i++) if (val[i] < 0) {
    u128 c = ~(rowU[rowOf[i]] | colU[colOf[i]] | boxU[boxOf[i]]) & FULL;
    int n = pc(c);
    if (!n) { deadEnds++; return; }
    if (n < bestn) { bestn = n; best = i; bestc = c; if (n == 1) break; }
  }
  if (bestn > 1) branchNodes++;
  int r = rowOf[best], c = colOf[best], b = boxOf[best];
  while (bestc) {
    int v = low(bestc); bestc &= bestc - 1;
    val[best] = v; rowU[r] |= bit(v); colU[c] |= bit(v); boxU[b] |= bit(v);
    search(left - 1);
    val[best] = -1; rowU[r] ^= bit(v); colU[c] ^= bit(v); boxU[b] ^= bit(v);
    if (nsol >= limit || aborted) return;
  }
}
// load a puzzle (clue[i] != 0 means cell i shows g[i]); returns number of blanks
static int load(const int *g, const char *clue) {
  memset(rowU, 0, sizeof rowU); memset(colU, 0, sizeof colU); memset(boxU, 0, sizeof boxU);
  int left = 0;
  for (int i = 0; i < NC; i++) {
    if (clue[i]) { val[i] = g[i]; rowU[rowOf[i]] |= bit(g[i]); colU[colOf[i]] |= bit(g[i]); boxU[boxOf[i]] |= bit(g[i]); }
    else { val[i] = -1; left++; }
  }
  return left;
}
typedef struct { int nsol, aborted, blanks; unsigned long long nodes, branch, dead; double tFirst, tTotal; } Res;
static Res solve(const int *g, const char *clue, int lim, double cap) {
  Res R; R.blanks = load(g, clue);
  nodes = branchNodes = deadEnds = 0; nsol = 0; limit = lim; aborted = 0; tcap = cap; tFirst = -1; t0 = now();
  search(R.blanks);
  R.tTotal = now() - t0; R.nsol = nsol; R.aborted = aborted; R.nodes = nodes; R.branch = branchNodes; R.dead = deadEnds; R.tFirst = tFirst;
  return R;
}
// repeat a fast solve to get a stable time
static Res solve_timed(const int *g, const char *clue, int lim, double cap) {
  Res R = solve(g, clue, lim, cap);
  if (R.tTotal > 0.02 || R.aborted) return R;
  int reps = 1; double tot = R.tTotal, first = R.tFirst;
  while (tot < 0.2 && reps < 2000000) { Res Q = solve(g, clue, lim, cap); tot += Q.tTotal; first += Q.tFirst; reps++; }
  R.tTotal = tot / reps; R.tFirst = first / reps; return R;
}

// ---------- (a) verify a completed board, (b) one propagation pass ----------
static int verify(const int *g) {            // O(N^2): one mask per row, column and box
  u128 r[128], c[128], b[128]; memset(r, 0, sizeof r); memset(c, 0, sizeof c); memset(b, 0, sizeof b);
  for (int i = 0; i < NC; i++) {
    u128 x = bit(g[i]);
    if ((r[rowOf[i]] | c[colOf[i]] | b[boxOf[i]]) & x) return 0;
    r[rowOf[i]] |= x; c[colOf[i]] |= x; b[boxOf[i]] |= x;
  }
  return 1;
}
static int verify_pairs(const int *g) {      // the literal `IsValid`: compare pairs of cells
  for (int r = 0; r < N; r++) for (int c1 = 0; c1 < N; c1++) for (int c2 = 0; c2 < N; c2++)
    if (g[r * N + c1] == g[r * N + c2] && c1 != c2) return 0;
  for (int c = 0; c < N; c++) for (int r1 = 0; r1 < N; r1++) for (int r2 = 0; r2 < N; r2++)
    if (g[r1 * N + c] == g[r2 * N + c] && r1 != r2) return 0;
  for (int i = 0; i < NC; i++) for (int j = 0; j < NC; j++)
    if (boxOf[i] == boxOf[j] && g[i] == g[j] && i != j) return 0;
  return 1;
}
static int one_pass(void) {                  // candidates of every blank once; returns number of forced cells
  int forced = 0;
  for (int i = 0; i < NC; i++) if (val[i] < 0) {
    u128 c = ~(rowU[rowOf[i]] | colU[colOf[i]] | boxU[boxOf[i]]) & FULL;
    if (pc(c) == 1) forced++;
  }
  return forced;
}

// ---------- puzzle generation ----------
static void shuffle(int *a, int n) { for (int i = n - 1; i > 0; i--) { int j = rnd() % (i + 1); int t = a[i]; a[i] = a[j]; a[j] = t; } }
static void make_solution(void) {
  // pattern grid, then a random element of the symmetry group
  int rp[128], cp[128], lab[128], bands[128], stacks[128], tmp[128];
  for (int k = 0; k < NB; k++) bands[k] = k; shuffle(bands, NB);
  for (int k = 0; k < NB; k++) { for (int i = 0; i < M; i++) tmp[i] = i; shuffle(tmp, M); for (int i = 0; i < M; i++) rp[k * M + i] = bands[k] * M + tmp[i]; }
  for (int k = 0; k < M; k++) stacks[k] = k; shuffle(stacks, M);
  for (int k = 0; k < M; k++) { for (int i = 0; i < NB; i++) tmp[i] = i; shuffle(tmp, NB); for (int i = 0; i < NB; i++) cp[k * NB + i] = stacks[k] * NB + tmp[i]; }
  for (int v = 0; v < N; v++) lab[v] = v; shuffle(lab, N);
  for (int r = 0; r < N; r++) for (int c = 0; c < N; c++) {
    int R = rp[r], C = cp[c];
    sol[r * N + c] = lab[(NB * (R % M) + R / M + C) % N];
  }
}
// solvable by "last remaining candidate" alone?
static int *elist;
static int forced_ok(const char *clue) {
  int ne = 0, left = load(sol, clue);
  for (int i = 0; i < NC; i++) if (val[i] < 0) elist[ne++] = i;
  int progress = 1;
  while (ne && progress) {
    progress = 0;
    for (int k = 0; k < ne; k++) {
      int i = elist[k];
      u128 c = ~(rowU[rowOf[i]] | colU[colOf[i]] | boxU[boxOf[i]]) & FULL;
      if (pc(c) == 1) {
        int v = low(c); val[i] = v; rowU[rowOf[i]] |= bit(v); colU[colOf[i]] |= bit(v); boxU[boxOf[i]] |= bit(v);
        elist[k--] = elist[--ne]; progress = 1;
      }
    }
  }
  (void)left; return ne == 0;
}
static int count(const char *clue) { int k = 0; for (int i = 0; i < NC; i++) k += clue[i]; return k; }
static void report(const char *tag, const char *clue, Res R) {
  int k = count(clue);
  printf("%-10s N=%3d clues=%5d (%5.1f%%) blanks=%5d  sols=%d%s  nodes=%llu branch=%llu dead=%llu  t_first=%.3es t_total=%.3es  nodes/s=%.3e blanks/s=%.3e\n",
         tag, N, k, 100.0 * k / NC, R.blanks, R.nsol, R.aborted ? "+CAP" : "", R.nodes, R.branch, R.dead, R.tFirst, R.tTotal,
         R.nodes / (R.tTotal > 0 ? R.tTotal : 1e-12), R.blanks / (R.tTotal > 0 ? R.tTotal : 1e-12));
  fflush(stdout);
}
// puzzle mode: bench puzzle M NB <N*N characters, '.' or '0' for a blank, 1-9 then A-Z for symbols> [capSec]
static int puzzle_main(int argc, char **argv) {
  M = atoi(argv[2]); NB = atoi(argv[3]); N = M * NB; NC = N * N; FULL = (((u128)1 << N) - 1);
  double cap = argc > 5 ? atof(argv[5]) : 60;
  sol = malloc(sizeof(int) * NC); rowOf = malloc(sizeof(int) * NC); colOf = malloc(sizeof(int) * NC); boxOf = malloc(sizeof(int) * NC);
  val = malloc(sizeof(int) * NC); char *clue = malloc(NC);
  for (int i = 0; i < NC; i++) { rowOf[i] = i / N; colOf[i] = i % N; boxOf[i] = (rowOf[i] / M) * M + colOf[i] / NB; }
  if ((int)strlen(argv[4]) != NC) { printf("need %d characters\n", NC); return 1; }
  for (int i = 0; i < NC; i++) { char ch = argv[4][i];
    if (ch == '.' || ch == '0') { clue[i] = 0; sol[i] = 0; }
    else { clue[i] = 1; sol[i] = (ch >= '1' && ch <= '9') ? ch - '1' : ch - 'A' + 9; } }
  report("puzzle", clue, solve_timed(sol, clue, 2, cap));
  return 0;
}
// batch mode: bench batch M NB file  -- one puzzle per line, same format as puzzle mode
static int cmp_ull(const void *a, const void *b) { unsigned long long x = *(unsigned long long *)a, y = *(unsigned long long *)b; return x < y ? -1 : x > y; }
static int batch_main(int argc, char **argv) {
  (void)argc;
  M = atoi(argv[2]); NB = atoi(argv[3]); N = M * NB; NC = N * N; FULL = (((u128)1 << N) - 1);
  sol = malloc(sizeof(int) * NC); rowOf = malloc(sizeof(int) * NC); colOf = malloc(sizeof(int) * NC); boxOf = malloc(sizeof(int) * NC);
  val = malloc(sizeof(int) * NC); char *clue = malloc(NC), *hard = malloc(NC + 1); int *hsol = malloc(sizeof(int) * NC);
  for (int i = 0; i < NC; i++) { rowOf[i] = i / N; colOf[i] = i % N; boxOf[i] = (rowOf[i] / M) * M + colOf[i] / NB; }
  FILE *f = fopen(argv[4], "r"); char *line = malloc(NC + 16); int cnt = 0, uniq = 0, clues = 0;
  unsigned long long *nd = malloc(sizeof(unsigned long long) * 100000), tot = 0, mx = 0; double tt = 0;
  while (fgets(line, NC + 16, f) && cnt < 100000) {
    if ((int)strlen(line) < NC) continue;
    for (int i = 0; i < NC; i++) { char ch = line[i];
      if (ch == '.' || ch == '0') { clue[i] = 0; sol[i] = 0; } else { clue[i] = 1; sol[i] = (ch >= '1' && ch <= '9') ? ch - '1' : ch - 'A' + 9; } }
    Res R = solve(sol, clue, 2, 60);
    uniq += (R.nsol == 1 && !R.aborted); nd[cnt++] = R.nodes; tot += R.nodes; tt += R.tTotal; clues = count(clue);
    if (R.nodes > mx) { mx = R.nodes; memcpy(hard, line, NC); hard[NC] = 0; memcpy(hsol, sol, sizeof(int) * NC); }
  }
  qsort(nd, cnt, sizeof(unsigned long long), cmp_ull);
  printf("batch N=%d: %d puzzles of %d clues, %d verified unique; nodes min=%llu median=%llu mean=%.1f max=%llu; total %.3es, %.3es per puzzle, %.3e nodes/s\n",
         N, cnt, clues, uniq, nd[0], nd[cnt / 2], (double)tot / cnt, mx, tt, tt / cnt, tot / tt);
  for (int i = 0; i < NC; i++) clue[i] = hard[i] != '.';
  printf("hardest: %s\n", hard); report("hardest", clue, solve_timed(hsol, clue, 2, 60));
  return 0;
}
int main(int argc, char **argv) {
  if (argc > 1 && !strcmp(argv[1], "puzzle")) return puzzle_main(argc, argv);
  if (argc > 1 && !strcmp(argv[1], "batch")) return batch_main(argc, argv);
  M = atoi(argv[1]); NB = atoi(argv[2]); rng ^= (uint64_t)atoi(argv[3]) * 0x9E3779B97F4A7C15ULL; for (int i = 0; i < 20; i++) rnd();
  double forcedBudget = argc > 4 ? atof(argv[4]) : 60, minBudget = argc > 5 ? atof(argv[5]) : 60, cap = argc > 6 ? atof(argv[6]) : 20;
  N = M * NB; NC = N * N; FULL = N == 128 ? ~(u128)0 : (((u128)1 << N) - 1);
  sol = malloc(sizeof(int) * NC); rowOf = malloc(sizeof(int) * NC); colOf = malloc(sizeof(int) * NC); boxOf = malloc(sizeof(int) * NC);
  val = malloc(sizeof(int) * NC); elist = malloc(sizeof(int) * NC);
  char *clue = malloc(NC), *clue2 = malloc(NC); int *order = malloc(sizeof(int) * NC);
  for (int i = 0; i < NC; i++) { rowOf[i] = i / N; colOf[i] = i % N; boxOf[i] = (rowOf[i] / M) * M + colOf[i] / NB; }
  make_solution();

  // (a) verification of a completed board
  { int reps = 0; double t = now(), el; int ok = 1; do { ok &= verify(sol); reps++; } while ((el = now() - t) < 0.2);
    printf("verify     N=%3d valid=%d  masks: %.3es per board (%.3e cells/s)", N, ok, el / reps, (double)NC * reps / el);
    reps = 0; t = now(); do { ok &= verify_pairs(sol); reps++; } while ((el = now() - t) < 0.2 && reps < 1000000);
    printf("   pairwise IsValid: %.3es per board, valid=%d\n", el / reps, ok); }

  // easy puzzle: remove clues while "last remaining candidate" alone still solves it
  memset(clue, 1, NC); for (int i = 0; i < NC; i++) order[i] = i; shuffle(order, NC);
  double tg = now(); int tried = 0;
  for (int k = 0; k < NC && now() - tg < forcedBudget; k++, tried++) { clue[order[k]] = 0; if (!forced_ok(clue)) clue[order[k]] = 1; }
  printf("gen-forced N=%3d tried %d of %d removals in %.1fs\n", N, tried, NC, now() - tg);
  // (b) one propagation pass over the easy puzzle
  { load(sol, clue); int reps = 0, f = 0; double t = now(), el; do { f = one_pass(); reps++; } while ((el = now() - t) < 0.2);
    printf("one-pass   N=%3d blanks=%d forced-now=%d  %.3es per pass (%.3e blanks/s)\n", N, NC - count(clue), f, el / reps, (double)(NC - count(clue)) * reps / el); }
  // (c) backtracking on the easy puzzle: solve and prove uniqueness
  report("forced", clue, solve_timed(sol, clue, 2, cap));

  // sparse puzzle: keep removing clues while the solver still proves uniqueness within a short per-check cap
  memcpy(clue2, clue, NC); int nk = 0; for (int i = 0; i < NC; i++) if (clue2[i]) order[nk++] = i; shuffle(order, nk);
  double checkCap = N <= 16 ? 0.25 : 2.0; tg = now(); int done = 0, removed = 0, capped = 0;
  for (int k = 0; k < nk && now() - tg < minBudget; k++, done++) {
    clue2[order[k]] = 0; Res R = solve(sol, clue2, 2, checkCap);
    if (R.nsol == 1 && !R.aborted) removed++; else { clue2[order[k]] = 1; capped += R.aborted; }
  }
  printf("gen-sparse N=%3d tried %d of %d clues in %.1fs: removed %d, kept %d because the check hit its %.2fs cap%s\n",
         N, done, nk, now() - tg, removed, capped, checkCap, done == nk ? " (full pass)" : " (budget reached)");
  report("sparse", clue2, solve_timed(sol, clue2, 2, cap));

  // random clue densities: keep a random fraction of the solution
  double fr[32] = {0.60, 0.50, 0.40, 0.35, 0.30, 0.25, 0.20, 0.10, 0.0}; int nfr = 9;
  if (getenv("DENS")) { nfr = 0; char *tok = strtok(getenv("DENS"), ","); while (tok && nfr < 32) { fr[nfr++] = atof(tok); tok = strtok(0, ","); } }
  for (int a = 0; a < nfr; a++) for (int s = 0; s < 3; s++) {
    for (int i = 0; i < NC; i++) order[i] = i; shuffle(order, NC);
    memset(clue2, 0, NC); int k = (int)(fr[a] * NC + 0.5); for (int i = 0; i < k; i++) clue2[order[i]] = 1;
    char tag[32]; snprintf(tag, sizeof tag, "dens%.2f", fr[a]);
    report(tag, clue2, solve_timed(sol, clue2, 2, cap));
  }
  return 0;
}
