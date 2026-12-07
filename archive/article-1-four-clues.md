# Four clues are never enough

*Two machine-checked proofs show that certain sudoku puzzles are doomed to ambiguity before anyone picks up a pencil. Neither proof looks at a single grid.*

A sudoku setter makes one promise: the puzzle has exactly one solution. Break it and the solver ends up guessing instead of deducing. So it is worth knowing which puzzles can never keep that promise, however cleverly their clues are placed.

For the familiar 9×9 grid, the best-known answer came in 2012, when Gary McGuire and his colleagues at University College Dublin showed that no puzzle with 16 clues has a unique solution. Their proof was a computer search that consumed millions of processor hours. It settled the question, but it did not say why.

The work described here takes the opposite route on a smaller cousin: the 6×6 sudoku, in which each row, each column and each of six 2×3 boxes must contain six symbols once each. There are reported to be 28,200,960 completed grids of this kind, few enough for a laptop to check every one. The rules of the exercise forbade exactly that. Each theorem had to be proved by taking one solution and explicitly building a second.

## The symbols are only names

The first theorem says that a 6×6 puzzle with four clues or fewer never has a unique solution.

The argument starts from the fact that sudoku does not care what the symbols are. Its rules only ask whether two cells hold the same symbol or different ones. Four clues can name at most four symbols, so at least two of the six are never mentioned. Call them A and B.

Take any solution and exchange every A with every B. Cells that matched still match and cells that differed still differ, so every row, column and box remains legal. The clues do not move, because none of them is an A or a B. And the grid has changed, because every row of a solved grid contains an A somewhere, and that cell now reads B.

That is the whole proof, but the proof assistant Lean 4 would not accept two of its steps on trust. One is that four clues cannot name five symbols. The other is that six different entries in a row must use up all six symbols. Both are instances of the pigeonhole principle, and both were proved the same way: tally how often each symbol occurs in a list, note that the six tallies add up to the length of the list, and let arithmetic do the rest.

## Swap two rows

The second theorem concerns shape rather than number. The grid's six rows come in three bands of two, each band running through a pair of boxes. If one band contains no clues at all, the puzzle cannot have a unique solution, no matter how many clues sit elsewhere.

This time the second solution comes from exchanging the band's two rows. Each row is still a legal row. Each column holds the same six entries in a different order. Each box in the band holds the same six entries too, since both rows pass through the same two boxes. The clues all lie outside the band, so they are untouched. And the grid is different, because a column cannot hold one symbol twice, so the two rows disagree in every position.

## One idea, twice

Both proofs are the same argument. Completed sudoku grids come in families related by symmetries: rename the symbols, or shuffle rows within a band, and one solution becomes another. A puzzle can have a unique solution only if its clues break every one of these symmetries. Each theorem identifies a symmetry that the clues have failed to break.

In the Lean file, a single two-line function that exchanges two things and leaves the rest alone does all the work. Applied to symbols it gives the first theorem, applied to rows the second, and applied to columns a companion result.

The finished file runs to about 400 lines, uses no external library, and checks in under two seconds. It rests only on the three standard axioms built into Lean's logic.

## What it is worth

The four-clue bound is not the sharpest known. Exhaustive searches are reported to put the true minimum for a 6×6 puzzle at eight clues, so puzzles with five, six or seven clues are also ambiguous, and this work does not explain why.

What it offers instead is a reason, and a reason that travels. Nothing in the symbol-swap argument depends on the number six. On paper, the same reasoning shows that an n×n sudoku with n − 2 clues or fewer is never unique, which for the 9×9 grid means seven. The proofs are also constructive. Given one solution, they hand over a second, which is what a puzzle-checking program wants when it rejects a faulty design.

## Next steps

**Count symbols, not clues.** The first proof only uses the fact that two symbols go unmentioned. A puzzle with 20 clues drawn from just four symbols is equally ambiguous, and that stronger statement should be a short addition.

**Finish the columns.** With 2×3 boxes, the column blocks are three wide, so there is one more column to play with. The companion theorem already shows that two clue-free columns in one block are enough.

**Close the gap from four to eight.** This is the hard part. The natural tool is the unavoidable set: a small pattern of cells in a solved grid that can be rearranged without disturbing anything else, so that every valid puzzle must place a clue inside it. The two theorems here are the simplest examples. A verified catalogue of larger ones might yield a proof of the eight-clue minimum that a person can read. It might also turn out that no short proof exists and the search is the only explanation available.

**Free the grid size.** Rewriting the definitions for boxes of any shape would turn two facts about one puzzle into two facts about all of them.
