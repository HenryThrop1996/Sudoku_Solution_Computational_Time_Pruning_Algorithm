# Seventeen, and nobody knows why

*A proof assistant can explain why a sudoku with too few clues is ambiguous, up to a point. Past that point, only brute force has ever worked. A series of machine-checked experiments shows where the line falls, and what it takes to make brute force affordable.*

Every published sudoku makes the same promise: there is exactly one way to finish it. In 2012 Gary McGuire, Bastian Tugemann and Gilles Civario at University College Dublin showed that a standard 9×9 puzzle cannot keep that promise with fewer than 17 clues. Their proof was a computer search reported to have used about seven million processor-hours. It settled the question and explained nothing.

So how much of the answer can be explained? Over a series of exercises, an AI system working in the proof assistant Lean 4 was asked to prove non-uniqueness results the hard way: no enumeration of grids, only explicit constructions that turn one solution into another. The results map out what reasoning can do, and where it stops.

## What symmetry buys

The first results concern a 6×6 grid with 2×3 boxes, later generalised to any grid whose boxes are *m* rows by *n* columns.

**Unused symbols.** Sudoku's rules only ask whether two cells match. If two symbols appear in no clue, swap them throughout a solution and you have a second solution. A grid with *mn* symbols and at most *mn* − 2 clues must leave two symbols unused. For the 9×9 grid that rules out seven clues or fewer.

**Empty bands.** If a horizontal band of boxes contains no clue, swap two of its rows. The same works for two columns of a vertical stack.

Lean checked both for every *m* and *n* at once. It also checked something easy to overlook: the empty-band result needs boxes at least two rows high, and that condition is exactly right. With boxes one row high, the grid is a Latin square, and a single missing row is always forced by the columns. The theorem is true if and only if the band has two rows to swap.

## Sets you cannot avoid

Both results are instances of one idea. An *unavoidable set* is a group of cells in a solved grid that can be refilled another way without breaking any rule. Every valid puzzle must put a clue in each one.

A third theorem handled a more intricate case: a 3×3 block of cells, spread across three bands, in which three symbols cycle. With no clue inside, two of the symbols can be exchanged on those nine cells alone. A sharper version showed one clue is still not enough. Counting the twelve possible refills shows that two clues do pin the block down, but only if they differ in row, column and symbol.

There was a lesson about proof technique along the way. The first version of the counting argument split into cases on every symbol, which doubles the work per symbol. At six symbols it took a second. At nine it took seven. At twelve it failed. Replacing it with a single pigeonhole lemma about lists made the cost flat: 25 symbols compile about as fast as six.

## The puzzle that wasn't

The next exercise turned the question around: prove that a particular 11-clue puzzle has exactly one solution, by deduction alone.

The deduction used one rule. A cell that can see five different symbols in its row, column and box must hold the sixth. Sixteen of the 25 blank cells fell this way. Then the rule ran out.

It ran out because the claim was false. The puzzle has three solutions. In the simplest alternative, four cells at the corners of a rectangle, reading `4 1` over `1 4`, swap to `1 4` over `4 1`. None of the four was a clue. It is the smallest unavoidable set there is, and the puzzle had missed it.

Lean proved all of this: the sixteen forced cells, the second and third solutions, and that none of the other nine cells is determined. One extra clue on the rectangle repairs the puzzle, and the same single rule then solves it completely.

A competition solver would have met the same wall. The rule is the first one anyone learns, and on a 6×6 grid it is fast. But competition puzzles are guaranteed unique, and some advanced techniques rely on that guarantee. On this puzzle they would have produced a confident wrong answer.

## Why 17 resists

A puzzle is uniquely solvable exactly when its clues hit every unavoidable set of its solution. So the minimum number of clues for a grid is the size of the smallest set of cells that hits them all. That is a covering problem, and covering problems rarely have formulas.

Worse, the answer is different for every grid. An exhaustive search of the 6×6 case, run for this article, makes the point. There are 28,200,960 completed 6×6 grids, which fall into 49 families under symmetry. No family has a 7-clue puzzle. Only 29 of the 49 have an 8-clue puzzle. Eighteen need nine, and two need at least ten.

Simple arguments do not find that boundary. The symmetry theorems above give five clues for 6×6, against a true answer of eight, and eight for 9×9, against 17. A quick count of disjoint unavoidable sets, the next obvious tool, gave bounds anywhere from four to nine across the 49 families. For the tiny 4×4 grid the same count gives four in both families, which is the right answer, and that is why 4×4 has a pencil-and-paper proof.

Nothing forbids a short proof for 9×9. Hardness results apply to sudoku of unbounded size, not to one fixed grid. But a proof would have to be tight on the rare grids that reach 17 and still dispose of five billion others, each with its own pattern of unavoidable sets. The likelier future is the one the four-colour theorem took: the search stays, but a proof assistant checks it.

## Taming brute force

If search is unavoidable, the question is how to shrink it. Three ideas do nearly all the work.

**Symmetry first.** Relabel the symbols, shuffle rows within bands, bands among themselves, the same for columns, and transpose if the boxes are square. The number of such operations is

(*mn*)! × (*m*!)ⁿ × *n*! × (*n*!)ᵐ × *m*! (× 2 if *m* = *n*).

For 9×9 that is 1,218,998,108,160. It cuts the 6.67 × 10²¹ grids to 5,472,730,538 families, a factor within 0.005 per cent of the full group size, because almost no 9×9 grid has a symmetry of its own. Small grids are different. The 6×6 group has 2,488,320 elements but the saving is only 575,530-fold, because 48 of the 49 families have self-symmetries.

**Hit the unavoidable sets.** Do not test every choice of clues. Enumerate only those that touch every known unavoidable set, and call the solver on the survivors. In the 6×6 search this cut 409 million solver calls to 957.

**Never revisit.** Once a cell has been tried as a clue at some point in the search, later branches at that point leave it out. Add a bound from disjoint unavoidable sets, which each need their own clue. Each of these cut the 6×6 search by a further factor of about three.

Together they turn an estimated 15 processor-years into a twentieth of a second for 6×6. For 9×9 the same ideas turn 2 × 10³⁸ candidate pairs into a job a supercomputer finished in a year.

## What comes next

The 6×6 search is now small enough to verify formally: 49 grids and a few hundred thousand search steps. A Lean proof that eight is the minimum, with every step checked, is within reach. It would be the first rung of a ladder whose top is a verified proof of 17.

Whether anyone will ever know *why* it is 17 is another matter. The experiments here suggest the number is less a law than an accident of covering: the point where, on the luckiest grids, 17 cells can just reach every unavoidable set.
