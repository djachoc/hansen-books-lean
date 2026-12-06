# Probability and Statistics for Economists: records

> Hansen, Bruce E. (2022). *Probability and Statistics for Economists*. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3.

The records follow the manuscript that the author made public, dated 7 September 2021 (xvi + 383 pages). Theorem, equation, exercise and page numbers are the manuscript's and can differ from the printed book. See the [disclaimer](../../README.md#disclaimer).

## Files

| File | Holds |
|:--|:--|
| `appendix_a.md`, `chNN.md`, `notation.md` | Every theorem, definition, assumption, proposition and condition the book declares, and the definitions, results and procedures it gives in running text |
| `exercises_chNN.md` | Every exercise, as posed. The book gives no solutions, so each is marked UNVERIFIED |
| `examples_chNN.md` | Every worked example, empirical illustration and program listing |

Each file has a folder of the same name (`ch04/` for `ch04.md`) that holds the same records, one page each, with a list of them. GitHub typesets the mathematics of a page only up to a limit. A file whose records fit within it holds them all. For the 21 of the 55 files that go past it, the file lists the parts of the chapter, and the parts are in its folder (`part_01.md`, `part_02.md`, and so on), each within the limit. In the table below, the name of a chapter opens its file and a count opens the list of pages.

**1,357 records**: 409 Definition, 311 Example, 230 Theorem, 221 Exercise, 154 Result, 29 Procedure, 2 Condition, 1 Assumption. 385 of them have a Lean 4 proof, and [`../lean_index.tsv`](../lean_index.tsv) lists them. For 4 of these the proof adds a condition that the book does not state, and one is partial: their notes say so.

| Chapter | Title | Records | Exercises | Examples | Lean proofs |
|:--|:--|--:|--:|--:|--:|
| [`notation`](notation.md) | Notation | [3](notation/README.md) | 0 | 0 | 0 |
| [`ch01`](ch01.md) | Basic Probability Theory | [38](ch01/README.md) | [22](exercises_ch01/README.md) | [33](examples_ch01/README.md) | 15 |
| [`ch02`](ch02.md) | Random Variables | [72](ch02/README.md) | [22](exercises_ch02/README.md) | [58](examples_ch02/README.md) | 32 |
| [`ch03`](ch03.md) | Parametric Distributions | [61](ch03/README.md) | [14](exercises_ch03/README.md) | [3](examples_ch03/README.md) | 33 |
| [`ch04`](ch04.md) | Multivariate Distributions | [75](ch04/README.md) | [24](exercises_ch04/README.md) | [47](examples_ch04/README.md) | 34 |
| [`ch05`](ch05.md) | Normal and Related Distributions | [38](ch05/README.md) | [19](exercises_ch05/README.md) | [3](examples_ch05/README.md) | 28 |
| [`ch06`](ch06.md) | Sampling | [67](ch06/README.md) | [17](exercises_ch06/README.md) | [19](examples_ch06/README.md) | 30 |
| [`ch07`](ch07.md) | Law of Large Numbers | [28](ch07/README.md) | [14](exercises_ch07/README.md) | [22](examples_ch07/README.md) | 17 |
| [`ch08`](ch08.md) | Central Limit Theory | [28](ch08/README.md) | [11](exercises_ch08/README.md) | [7](examples_ch08/README.md) | 20 |
| [`ch09`](ch09.md) | Advanced Asymptotic Theory* | [31](ch09/README.md) | 0 | [2](examples_ch09/README.md) | 22 |
| [`ch10`](ch10.md) | Maximum Likelihood Estimation | [50](ch10/README.md) | [16](exercises_ch10/README.md) | [30](examples_ch10/README.md) | 23 |
| [`ch11`](ch11.md) | Method of Moments | [39](ch11/README.md) | [11](exercises_ch11/README.md) | [19](examples_ch11/README.md) | 17 |
| [`ch12`](ch12.md) | Numerical Optimization | [32](ch12/README.md) | [4](exercises_ch12/README.md) | [17](examples_ch12/README.md) | 2 |
| [`ch13`](ch13.md) | Hypothesis Testing | [44](ch13/README.md) | [13](exercises_ch13/README.md) | [18](examples_ch13/README.md) | 15 |
| [`ch14`](ch14.md) | Confidence Intervals | [22](ch14/README.md) | [12](exercises_ch14/README.md) | [3](examples_ch14/README.md) | 9 |
| [`ch15`](ch15.md) | Shrinkage Estimation | [18](ch15/README.md) | [5](exercises_ch15/README.md) | [2](examples_ch15/README.md) | 12 |
| [`ch16`](ch16.md) | Bayesian Methods | [36](ch16/README.md) | [7](exercises_ch16/README.md) | [15](examples_ch16/README.md) | 15 |
| [`ch17`](ch17.md) | Nonparametric Density Estimation | [37](ch17/README.md) | [7](exercises_ch17/README.md) | [8](examples_ch17/README.md) | 17 |
| [`ch18`](ch18.md) | Empirical Process Theory | [33](ch18/README.md) | [3](exercises_ch18/README.md) | [5](examples_ch18/README.md) | 10 |
| [`appendix_a`](appendix_a.md) | Mathematics Reference | [73](appendix_a/README.md) | 0 | 0 | 34 |

## How to read a record

| Line | Holds |
|:--|:--|
| `### <Type> <ID>` | The heading: the type of the record and its ID |
| **Depends on:** | Other records this one needs (same book: bare ID. Other book: `slug :: ID`) |
| **Status.** | Only on exercises: UNVERIFIED, an exercise the book poses without a solution |
| **Regime.** | The hypotheses in one line (sampling scheme, moment and rank conditions) |
| **Delivers.** | What the result yields, in one line |
| **Statement.** | The book's own words and formulas, verbatim |
| **Referenced equations:** | The numbered equations the record cites, copied in so it can be read alone |
| **Proof.** | The book's own argument, verbatim, or `Not proved in source.` with the book's pointer |
| **Note (printed slip).** | An error that is in the manuscript itself, left as printed, with the reading to take |
| **Note (addendum).** | A correction, a missing condition or an omitted proof step for what is printed |
| **Note.** | Where the record comes from: section, lines of the working copy, manuscript page |
| **Note (references).** | Full references, with DOI, ISBN or JSTOR, for the works the record cites |
| **Note (machine verification):** | A link to the Lean 4 proof of the result, at the lines that hold it. The link reads *Lean 4 proof*, *Lean 4 proof, with an added condition* (the note names the condition) or *Partial Lean 4 proof* (the note says what is proved and what is not) |

- An ID such as `Theorem 8.6` or `Exercise 4.12` is the book's own label. An ID in parentheses names something the book states without a label, and it starts with the section number: `Definition (1.1 uncertainty variability and randomness)`.
- `hansen_2022_econometrics :: ID` points to a record of *Econometrics*, in [`../econometrics/`](../econometrics).
- The lines given in a **Note** are those of the maintainer's working copy of the chapter, which is not part of this repository.
- A machine-verification note links first to the main Lean declaration. Other declarations filed under the same result follow, each by its name: other forms of the result, and lemmas that it rests on.
- Figures are not reproduced. The text marks where each one stood.
- The formulas are spelled so that GitHub, VS Code and sites built on KaTeX all typeset them: `\vert` for a bar, `\lt` for a less-than sign, `\mathop{\mathrm{var}}\nolimits` for an operator name, and the Unicode letter for a blackboard, script or bold Latin letter (𝔼, ℱ, 𝑿), which GitHub would otherwise show as a plain letter in Chrome and Edge. A formula in a line of text that would be wider than the page is written as a row of formulas, cut before its relation signs, so that the browser can break the line. The mathematics is the book's. The same records are in [`../../records-vscode/`](../../records-vscode) with the formulas in ordinary LaTeX, and in [`../../records-alldayta/`](../../records-alldayta) spelled for alldayta.
