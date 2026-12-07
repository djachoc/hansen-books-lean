<p align="center">
  <img src="assets/banner_readme.png" alt="Records, knowledge graphs and Lean 4 proofs for two books by Bruce E. Hansen" width="100%">
</p>

# hansen-books-lean

<p align="center">
  <img src="https://img.shields.io/badge/Lean-4.34.1-0f6e73" alt="Lean 4.34.1">
  <img src="https://img.shields.io/badge/Mathlib-pinned-083d4a" alt="Mathlib pinned">
  <img src="https://img.shields.io/badge/records-3%2C673-5b7a80" alt="3,673 records">
  <img src="https://img.shields.io/badge/Lean_proofs-1%2C069-5b7a80" alt="1,069 Lean proofs">
  <img src="https://img.shields.io/badge/sorry-0-e0891c" alt="no sorry">
  <img src="https://img.shields.io/badge/license-Apache--2.0-f4b942" alt="Apache 2.0 license">
</p>

[David T. Jacho-Chávez](https://www.davidjachochavez.org)

> [!IMPORTANT]
> The records follow the drafts of the two books that Bruce E. Hansen made public, dated 7 September 2021, and not the editions published by Princeton University Press in 2022. The published editions are the definitive versions of both books. The drafts are not identical to them: wording, results, numbering and page references can differ. Check any result against the published book before citing it.

This repository covers two books by Bruce E. Hansen, *Probability and Statistics for Economists* and *Econometrics*. It holds one record for each theorem, definition, example and exercise, a proof in <a href="https://lean-lang.org"><picture><source media="(prefers-color-scheme: dark)" srcset="assets/lean-logo-official-TM-white-2400x900.svg"><img src="assets/lean-logo-official-TM-transparent-2400x900.svg" alt="Lean" height="18" align="absmiddle"></picture></a> 4 for 1,069 of those records (20 of them partial, as each of those records says), and a knowledge graph of the links between them.

| | Probability and Statistics | Econometrics | Both books |
|:--|--:|--:|--:|
| Records | 1,357 | 2,316 | 3,673 |
| Records with a Lean proof | 385 | 684 | 1,069 |
| Of these, with an added condition | 4 | 11 | 15 |
| Of these, partial | 1 | 19 | 20 |
| Lean files | 213 | 951 | 1,164 |
| Lean declarations checked for axioms | 1,965 | 6,392 | 8,357 |
| Links in the knowledge graph | 3,218 | 6,639 | 10,373 |

The graph of both books has 516 links that go from one book to the other.

## Disclaimer

The records were extracted from the last PDF versions of *Probability and Statistics for Economists* and *Econometrics* that Bruce E. Hansen made publicly available, both dated 7 September 2021. They were not extracted from the copy-edited versions published by Princeton University Press, so wording, numbering and page references may differ from the printed books. The author regards the published editions as the definitive versions. Bruce E. Hansen holds all copyrights in the two books, and their text is reproduced here for study and teaching. The notes, the Lean code and the graphs were prepared by David T. Jacho-Chávez, who maintains this repository. Any error they contain, or that the extraction introduced, is his alone.

## What is here

| Folder | Holds |
|:--|:--|
| [`records/`](records) | The records, as one Markdown file per chapter (a long chapter is in parts, so that GitHub typesets every formula) and as one page per record, in [`probability-statistics/`](records/probability-statistics) and [`econometrics/`](records/econometrics). [`lean_index.tsv`](records/lean_index.tsv) lists each record that has a Lean proof, with the file and lines of the proof and how much of the result it covers. |
| [`records-vscode/`](records-vscode), [`records-alldayta/`](records-alldayta) | The same records, one file per chapter, with the formulas spelled for two other readers: the Markdown preview of VS Code and [alldayta](https://app.alldayta.com/). The files in `records/` are spelled for GitHub. |
| [`lean/`](lean) | One Lake project with two libraries: `Hansen_PSE` for *Probability and Statistics for Economists* and `Hansen_METRICS` for *Econometrics*. |
| [`graph/`](graph) | The knowledge graph of both books in [`graphify-out/`](graph/graphify-out), and one graph for each book. |
| [`scripts/`](scripts), [`assets/`](assets) | The script that draws the picture of the example below, and the images of this page. |

## Reading a record

A record keeps the statement and the proof as the book prints them and adds short notes. When the result is proved in Lean, the last note links to the proof. This is Theorem 4.10 of *Probability and Statistics for Economists*, with its long notes cut short and its long lines broken to fit this page:

```markdown
### Theorem 4.10

**Depends on:** Definition (4.12 uncorrelated random variables), Theorem 4.9

**Regime.** Uncorrelated random variables.

**Delivers.** Additivity of variances.

**Statement.**
**Theorem 4.10** If $X$ and $Y$ are uncorrelated, then
$\mathop{\mathrm{var}}\nolimits[X+Y]=\mathop{\mathrm{var}}\nolimits[X]
+\mathop{\mathrm{var}}\nolimits[Y]$.

**Proof.**
This follows from the previous theorem, since uncorrelatedness means that
$\mathop{\mathrm{cov}}\nolimits(X, Y)=0$.

**Note (addendum).** Mathematical completion: Assumes
$\mathop{\mathrm{var}}\nolimits[X] \lt \infty$ [...]

**Note.** The following sentence sets the covariance term in the preceding
theorem to zero. Section [...]

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate
Students*, Version 5.0, [...]

**Note (machine verification):**
[Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L177-L184).
Also: [...]
```

- **Statement** and **Proof** are the text of the book. **Regime** and **Delivers** give the hypotheses and the conclusion in one line each.
- **Note (addendum)** adds a correction, a missing condition or an omitted proof step. **Note (printed slip)** marks an error in the manuscript, which is left as printed.
- **Note (machine verification)** opens the Lean file at the lines of the proof. For this record they are [lines 177 to 184 of `IndependenceAndCovariance.lean`](lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L177-L184). Its link says how much of the result Lean proves:

| The link reads | Lean proves |
|:--|:--|
| Lean 4 proof | The statement as the book gives it, with any condition that the addendum adds |
| Lean 4 proof, with an added condition | The statement under a condition that the book's proof needs but does not state. The note names it |
| Partial Lean 4 proof | A special case, or the result from a step taken as given. The note says what is proved and what is not |

The [record itself](records/probability-statistics/ch04/theorem_4_10.md) shows the formulas typeset. The README of each records folder lists the chapters and explains every field.

## Building the Lean proofs

The build needs [Git](https://git-scm.com/downloads) and [elan](https://github.com/leanprover/elan), which installs the Lean version pinned in [`lean/lean-toolchain`](lean/lean-toolchain).

Windows (PowerShell):

```powershell
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1
```

macOS and Linux:

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

Then, on any system:

```bash
cd lean
lake exe cache get
lake build
lake env lean tools/AxiomAudit.lean
```

`lake exe cache get` downloads the compiled files of Mathlib. `lake build` then compiles [Stat-Lean](https://github.com/djachoc/Stat-Lean) and the two libraries, which takes about three hours on an eight-core desktop. The last command checks every declaration defined in the two libraries, including private declarations, and fails if one depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. The two lines report the public counts and the total checked for each library.

```
AXIOM AUDIT PASSED: 1965 Hansen_PSE public declarations (... checked)
AXIOM AUDIT PASSED: 6392 Hansen_METRICS public declarations (... checked)
```

The Lean files contain no `sorry`, `admit`, `native_decide` or `axiom` declaration.

## Using the knowledge graph

Each record is a node of the graph, and each link says that one record cites, uses or shares an object with another.

**Without installing anything.** After cloning, open `graph/graphify-out/graph.html` in a browser. The page loads its drawing library from the web. [`GRAPH_REPORT.md`](graph/graphify-out/GRAPH_REPORT.md) lists the groups of related records and the most connected ones.

**With graphify.** [graphify](https://github.com/Graphify-Labs/graphify) queries the graph from a terminal or from inside a coding assistant. It is installed with [uv](https://docs.astral.sh/uv/).

Windows (PowerShell):

```powershell
winget install --id=astral-sh.uv -e
uv tool install graphifyy
graphify install
```

macOS:

```bash
brew install uv
uv tool install graphifyy
graphify install
```

Linux:

```bash
curl -LsSf https://astral.sh/uv/install.sh | sh
uv tool install graphifyy
graphify install
```

The package is named `graphifyy`, with a double y. `graphify install` adds the graphify skill for the coding assistant that is its default. `graphify install --platform <name>` chooses another, and `graphify install --help` lists the names.

**Asking a question.** Open the `graph/` folder in a coding assistant and type the question after `/graphify query`, in your own words. The assistant picks the words of the question that occur in the names of the records, searches the graph and answers in prose from the records it finds. The [example](#example-why-the-probit-log-likelihood-is-concave) below shows such a question and its answer. Do not run `/graphify .` in this repository: it builds a new graph from the files and replaces the one provided here.

**From a terminal.** The same searches run without an assistant, from the `graph/` folder:

```bash
graphify query "heteroskedasticity robust covariance matrix estimator"
graphify path "bootstrap delta method" "continuous mapping theorem"
graphify explain "[PSE] Theorem 7.7"
```

`query` matches its words against the names of the records and returns the best matches with the records linked to them, so it works best with the terms of a topic. `path` returns the shortest chain of links between the two records that match its words best. `explain` returns one record with its links, and takes the start of the name the graph gives the record. It lists the first 20 links and counts the others by file. A name starts with `[PSE]` or `[ECON]` in the graph of both books. To search one book alone, add `--graph econometrics/graph.json` or `--graph probability-statistics/graph.json`. The names in those graphs have no prefix.

### Example: why the probit log-likelihood is concave

**Prompt.** Put to a coding assistant opened on the `graph/` folder:

```
/graphify query "Section 25.5 of Econometrics says the probit log-likelihood is
globally concave because the normal distribution function is log concave. I can
follow the steps, but I do not see why it is true. Explain the derivation: what
exactly has to be positive, and is there a more direct reason for it? Then tell
me whether the same fact is behind any result of Econometrics outside the
chapter on binary choice."
```

**Answer.** The probit log-likelihood is a sum of terms $\log \Phi(\pm X_i'\beta)$, with the sign set by $Y_i$. By (25.7) its negative Hessian is $\sum_i X_i X_i' H(\pm X_i'\beta)$, where $H(x) = \lambda(x)(x + \lambda(x))$ is minus the second derivative of $\log \Phi(x)$ and $\lambda = \phi/\Phi$ is the inverse Mills ratio. The log-likelihood is concave when $H(x) > 0$ at every $x$. For $x < 0$ this is not obvious, because $x + \lambda(x)$ is then a difference. Result 25.5 gets it from a general fact: a log concave density has a log concave distribution function, and $\phi$ is log concave.

The addendum note of the record gives a direct reason. By Theorem 5.8 of *Probability and Statistics for Economists*, a standard normal $U$ has $\mathrm{var}[U \mid U < x] = 1 - x\lambda(x) - \lambda(x)^2$, so

$$H(x) = 1 - \mathrm{var}[U \mid U < x].$$

The curvature of the probit log-likelihood at $x$ is the share of its variance that a standard normal variable loses when it is truncated at $x$. Truncation removes some of the variance and never all of it, so $0 < H(x) < 1$. The note adds a condition the book leaves implicit: the negative Hessian is positive definite, and the estimator unique, only when the regressors have full column rank.

In the graph, the record of Result 25.5 has one link that leaves *Econometrics*, and it goes to Theorem 5.8. Five other records of *Econometrics* link to that theorem. All five are in Chapter 27, on censoring and sample selection, and the graph has no direct link between Result 25.5 and any of them. Two use the same variance:

- **Result 27.10, Heckman's selection model.** The selected sample has $E[Y \mid X, Z, S = 1] = X'\beta + \sigma_{21}\lambda(Z'\gamma)$. The addendum note of the record also derives the error variance of that regression, $\sigma^2 - \sigma_{21}^2 H(Z'\gamma)$, with the same $H$. The first step of Heckman's estimator is a probit of $S$ on $Z$, where a selected observation enters the Hessian with weight $H(Z_i'\gamma)$. In the second step the same number, times $\sigma_{21}^2$, is the variance that selection takes from the error of that observation. This is why the second-step errors are heteroskedastic.
- **Result 27.4, Greene's formula.** Least squares on censored data $Y = \max(Y^{\ast}, 0)$ with normal regressors estimates $\beta(1 - \pi)$, where $\pi$ is the probability of censoring. The derivation applies parts 6 and 8 of Theorem 5.8 to $Y^{\ast} \sim \mathrm{N}(\alpha, \sigma_Y^2)$. With $a = \alpha/\sigma_Y$, the truncated variance is $\sigma_Y^2(1 - H(a))$ and the term that comes from the truncated mean is $\sigma_Y^2 H(a)$. They add to $\sigma_Y^2$ for every $a$, and that is why every slope shrinks by the same factor. The book cites Theorems 5.7.6 and 5.7.8 at this step. The printed-slip note of the record corrects the reference, and the link in the graph goes to Theorem 5.8.

One function carries the three results. $H$ makes the probit log-likelihood concave in Chapter 25. In Chapter 27 it is what selection takes from the error variance of Heckman's second step, and what cancels in Greene's formula. The one record of Chapter 27 that the graph links to Result 25.5 directly is Result 27.5, on the concavity of the Tobit log-likelihood. That link is the expected one: it is the same argument, written as $\lambda'(u) < 0$ with $\lambda' = -H$ from part 7 of Theorem 5.7 of *Probability and Statistics for Economists*.

**Lookups.** The answer rests on these searches of the graph, run from `graph/`. The first one uses the terms of the prompt as they occur in the names of the records. A line break inside the quotes is part of the command, so each block can be pasted as it stands into bash, zsh or PowerShell:

```bash
graphify query "probit log likelihood global concavity
binary choice Hessian inverse Mills ratio" --budget 1200
graphify explain "[PSE] Theorem 5.8"
graphify path "probit global concavity" "Heckman selected sample" --undirected
```

The last one returns the relation between the two results of *Econometrics* on one line, broken here at the arrows:

```
[ECON] Result (25.5 global concavity of probit and logit log-likelihoods)
  --cites--> [PSE] Theorem 5.8 (Moments of the Truncated Normal Distribution)
  <--cites-- [ECON] Result (27.10 selected sample CEF in Heckman model)
```

**Picture.** The script draws the six records and the six links between them, each link read from the graph:

```bash
uv run --with networkx --with matplotlib scripts/query_example.py
```

![One truncated normal variance behind probit, Heckman and censored regression](assets/query_example.png)

## Citation

Please cite the books for their results, and this repository for the records, the Lean code and the graphs. [`CITATION.cff`](CITATION.cff) has the entry for the repository.

- Hansen, Bruce E. (2022). *Probability and Statistics for Economists*. Princeton University Press. ISBN 978-0-691-23594-3.
- Hansen, Bruce E. (2022). *Econometrics*. Princeton University Press. ISBN 978-0-691-23589-9.

## Author and maintainer

[David T. Jacho-Chávez](https://www.davidjachochavez.org). Corrections are welcome as issues in this repository.

## License

The Lean code in `lean/` and the scripts in `scripts/` are under the [Apache License 2.0](LICENSE). The notes written for the records are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The text of the two books belongs to Bruce E. Hansen and is not licensed here. [`NOTICE`](NOTICE) gives the details.
