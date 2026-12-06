# Records for alldayta

The records of both books in the form to upload to [alldayta](https://app.alldayta.com/), one file per chapter. The files follow the rules by which alldayta finds the formulas of a text.

- [`probability-statistics/`](probability-statistics): *Probability and Statistics for Economists*, 55 files
- [`econometrics/`](econometrics): *Econometrics*, 88 files

File names, record headings and IDs are those of [`../records/`](../records), where the formulas are spelled for GitHub and a long chapter is divided into parts. Here every chapter is one file. The README of each book there ([Probability and Statistics](../records/probability-statistics/README.md), [Econometrics](../records/econometrics/README.md)) has the table of chapters and explains how to read a record. The machine-verification note, which links a record to its Lean 4 proof, is in the files of `../records/` and `../records-vscode/`, not here.

What differs from the files in [`../records-vscode/`](../records-vscode):

- Each file starts with a title and a line that names the book. It holds no HTML: no comment at the top, and a space where a table cell had a line break.
- An inline formula stands on one line, and a display formula stands between two lines of `$$`.
- A bar is written `\vert` in a formula and `&#124;` in the text. The end of a row is written `\cr`, and a backslash with a space `\nobreakspace`.
- A formula that would be taken for prose is written so that it is taken for a formula: `${2} \times 2$` when a number comes first, `$a_{i j}$` when two letters stand in a row.
