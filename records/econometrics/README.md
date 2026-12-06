# Econometrics: records

> Hansen, Bruce E. (2022). *Econometrics*. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9.

The records follow the manuscript that the author made public, dated 7 September 2021 (xxiv + 1019 pages). Theorem, equation, exercise and page numbers are the manuscript's and can differ from the printed book. See the [disclaimer](../../README.md#disclaimer).

## Files

| File | Holds |
|:--|:--|
| `appendix_a.md`, `appendix_b.md`, `chNN.md`, `notation.md` | Every theorem, definition, assumption, proposition and condition the book declares, and the definitions, results and procedures it gives in running text |
| `exercises_chNN.md` | Every exercise, as posed. The book gives no solutions, so each is marked UNVERIFIED |
| `examples_chNN.md` | Every worked example, empirical illustration and program listing |

Each file has a folder of the same name (`ch04/` for `ch04.md`) that holds the same records, one page each, with a list of them. GitHub typesets the mathematics of a page only up to a limit. A file whose records fit within it holds them all. For the 32 of the 88 files that go past it, the file lists the parts of the chapter, and the parts are in its folder (`part_01.md`, `part_02.md`, and so on), each within the limit. In the table below, the name of a chapter opens its file and a count opens the list of pages.

**2,316 records**: 784 Definition, 486 Exercise, 339 Result, 311 Theorem, 296 Example, 64 Procedure, 31 Assumption, 3 Proposition, 2 Condition. 684 of them have a Lean 4 proof, and [`../lean_index.tsv`](../lean_index.tsv) lists them. For 11 of these the proof adds a condition that the book does not state, and 19 are partial: their notes say so.

| Chapter | Title | Records | Exercises | Examples | Lean proofs |
|:--|:--|--:|--:|--:|--:|
| [`notation`](notation.md) | Notation | [3](notation/README.md) | 0 | 0 | 0 |
| [`ch01`](ch01.md) | Introduction | [28](ch01/README.md) | 0 | [2](examples_ch01/README.md) | 0 |
| [`ch02`](ch02.md) | Conditional Expectation and Projection | [88](ch02/README.md) | [22](exercises_ch02/README.md) | [35](examples_ch02/README.md) | 39 |
| [`ch03`](ch03.md) | The Algebra of Least Squares | [52](ch03/README.md) | [26](exercises_ch03/README.md) | [14](examples_ch03/README.md) | 22 |
| [`ch04`](ch04.md) | Least Squares Regression | [69](ch04/README.md) | [26](exercises_ch04/README.md) | [16](examples_ch04/README.md) | 40 |
| [`ch05`](ch05.md) | Normal Regression | [44](ch05/README.md) | [12](exercises_ch05/README.md) | [3](examples_ch05/README.md) | 22 |
| [`ch06`](ch06.md) | A Review of Large Sample Asymptotics | [28](ch06/README.md) | 0 | 0 | 19 |
| [`ch07`](ch07.md) | Asymptotic Theory for Least Squares | [66](ch07/README.md) | [28](exercises_ch07/README.md) | [13](examples_ch07/README.md) | 33 |
| [`ch08`](ch08.md) | Restricted Estimation | [43](ch08/README.md) | [22](exercises_ch08/README.md) | [3](examples_ch08/README.md) | 26 |
| [`ch09`](ch09.md) | Hypothesis Testing | [56](ch09/README.md) | [29](exercises_ch09/README.md) | [27](examples_ch09/README.md) | 20 |
| [`ch10`](ch10.md) | Resampling Methods | [95](ch10/README.md) | [31](exercises_ch10/README.md) | [18](examples_ch10/README.md) | 45 |
| [`ch11`](ch11.md) | Multivariate Regression | [59](ch11/README.md) | [15](exercises_ch11/README.md) | [1](examples_ch11/README.md) | 29 |
| [`ch12`](ch12.md) | Instrumental Variables | [79](ch12/README.md) | [27](exercises_ch12/README.md) | [25](examples_ch12/README.md) | 37 |
| [`ch13`](ch13.md) | Generalized Method of Moments | [55](ch13/README.md) | [28](exercises_ch13/README.md) | [4](examples_ch13/README.md) | 22 |
| [`ch14`](ch14.md) | Time Series | [94](ch14/README.md) | [22](exercises_ch14/README.md) | [26](examples_ch14/README.md) | 43 |
| [`ch15`](ch15.md) | Multivariate Time Series | [42](ch15/README.md) | [20](exercises_ch15/README.md) | [7](examples_ch15/README.md) | 14 |
| [`ch16`](ch16.md) | Non-Stationary Time Series | [47](ch16/README.md) | [14](exercises_ch16/README.md) | [12](examples_ch16/README.md) | 29 |
| [`ch17`](ch17.md) | Panel Data | [74](ch17/README.md) | [18](exercises_ch17/README.md) | [13](examples_ch17/README.md) | 29 |
| [`ch18`](ch18.md) | Difference in Differences | [10](ch18/README.md) | [8](exercises_ch18/README.md) | [5](examples_ch18/README.md) | 2 |
| [`ch19`](ch19.md) | Nonparametric Regression | [44](ch19/README.md) | [11](exercises_ch19/README.md) | [8](examples_ch19/README.md) | 15 |
| [`ch20`](ch20.md) | Series Regression | [42](ch20/README.md) | [18](exercises_ch20/README.md) | [11](examples_ch20/README.md) | 16 |
| [`ch21`](ch21.md) | Regression Discontinuity | [15](ch21/README.md) | [9](exercises_ch21/README.md) | [7](examples_ch21/README.md) | 4 |
| [`ch22`](ch22.md) | M-Estimators | [14](ch22/README.md) | [4](exercises_ch22/README.md) | [2](examples_ch22/README.md) | 6 |
| [`ch23`](ch23.md) | Nonlinear Least Squares | [23](ch23/README.md) | [10](exercises_ch23/README.md) | [7](examples_ch23/README.md) | 5 |
| [`ch24`](ch24.md) | Quantile Regression | [31](ch24/README.md) | [16](exercises_ch24/README.md) | [6](examples_ch24/README.md) | 8 |
| [`ch25`](ch25.md) | Binary Choice | [35](ch25/README.md) | [19](exercises_ch25/README.md) | [4](examples_ch25/README.md) | 14 |
| [`ch26`](ch26.md) | Multiple Choice | [35](ch26/README.md) | [18](exercises_ch26/README.md) | [11](examples_ch26/README.md) | 11 |
| [`ch27`](ch27.md) | Censoring and Selection | [20](ch27/README.md) | [11](exercises_ch27/README.md) | [2](examples_ch27/README.md) | 8 |
| [`ch28`](ch28.md) | Model Selection, Stein Shrinkage, and Model Averaging | [63](ch28/README.md) | [12](exercises_ch28/README.md) | [5](examples_ch28/README.md) | 25 |
| [`ch29`](ch29.md) | Machine Learning | [63](ch29/README.md) | [10](exercises_ch29/README.md) | [6](examples_ch29/README.md) | 22 |
| [`appendix_a`](appendix_a.md) | Matrix Algebra | [68](appendix_a/README.md) | 0 | [3](examples_appendix_a/README.md) | 31 |
| [`appendix_b`](appendix_b.md) | Useful Inequalities | [49](appendix_b/README.md) | 0 | 0 | 48 |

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

- An ID such as `Theorem 8.6` or `Exercise 4.12` is the book's own label. An ID in parentheses names something the book states without a label, and it starts with the section number: `Definition (1.1 econometrics)`.
- `hansen_2022_probabilitystatistics :: ID` points to a record of *Probability and Statistics for Economists*, in [`../probability-statistics/`](../probability-statistics).
- The lines given in a **Note** are those of the maintainer's working copy of the chapter, which is not part of this repository.
- A machine-verification note links first to the main Lean declaration. Other declarations filed under the same result follow, each by its name: other forms of the result, and lemmas that it rests on.
- Figures are not reproduced. The text marks where each one stood.
- The formulas are spelled so that GitHub, VS Code and sites built on KaTeX all typeset them: `\vert` for a bar, `\lt` for a less-than sign, `\mathop{\mathrm{var}}\nolimits` for an operator name, and the Unicode letter for a blackboard, script or bold Latin letter (𝔼, ℱ, 𝑿), which GitHub would otherwise show as a plain letter in Chrome and Edge. A formula in a line of text that would be wider than the page is written as a row of formulas, cut before its relation signs, so that the browser can break the line. The mathematics is the book's. The same records are in [`../../records-vscode/`](../../records-vscode) with the formulas in ordinary LaTeX, and in [`../../records-alldayta/`](../../records-alldayta) spelled for alldayta.
