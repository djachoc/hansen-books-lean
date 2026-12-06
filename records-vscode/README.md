# Records for VS Code

The records of both books with the formulas in ordinary LaTeX: `\operatorname{var}`, `\mathbb{E}`, `\boldsymbol{X}`, and `\tag{4.10}` for an equation number. The Markdown preview of VS Code typesets them.

- [`probability-statistics/`](probability-statistics): *Probability and Statistics for Economists*, 55 files
- [`econometrics/`](econometrics): *Econometrics*, 88 files

File names, record headings and IDs are those of [`../records/`](../records), where the formulas are spelled for GitHub and a long chapter is divided into parts. Here every chapter is one file. The README of each book there ([Probability and Statistics](../records/probability-statistics/README.md), [Econometrics](../records/econometrics/README.md)) has the table of chapters and explains how to read a record. A record with a Lean 4 proof ends with the same machine-verification note as there, which links to the proof in [`../lean/`](../lean).

Four things are changed so that VS Code finds every formula:

- A word joiner (`&#8288;`, which has no width) stands where a letter or a digit touches a dollar sign: `equals&#8288;${ }^{5}$`.
- A bar inside a table row is written `\vert`.
- `\Perp`, which KaTeX does not have, is written `\mathrel{\perp\!\!\!\perp}`.
- A dollar sign that is money has a backslash before it.
