[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Result (7.3 upper-tail criterion for convergence in probability)

**Depends on:** Definition 7.2

**Regime.** Sequence of real random variables, constant limit, every positive threshold, no moment condition.

**Delivers.** Equivalent upper-tail characterization of convergence in probability.

**Statement.**
The condition (7.1) can alternatively be written as

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert\gt\delta\right]=0 .
$$

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of upper-tail characterization): For every $n \ge 1$ and ${\delta \gt 0}$, $\lbrace\vert Z _ {n} - c\vert \gt \delta\rbrace = \Omega _ {n} \setminus \lbrace\vert Z _ {n} - c\vert \le \delta\rbrace \in ℱ _ {n}$ is the measurable complement of $\lbrace\vert Z _ {n} - c\vert \le \delta\rbrace$, so `Theorem 1.2` gives $ℙ[\vert Z _ {n} - c\vert \gt \delta] = 1 - ℙ[\vert Z _ {n} - c\vert \le \delta]$ and $\vert ℙ[\vert Z _ {n} - c\vert \gt \delta] - 0\vert = \vert ℙ[\vert Z _ {n} - c\vert \le \delta] - 1\vert$; hence $\lim _ {n \to \infty} ℙ[\vert Z _ {n} - c\vert \le \delta] = 1$ holds if and only if $\lim _ {n \to \infty} ℙ[\vert Z _ {n} - c\vert \gt \delta] = 0$ (matching Bass (2024, Definition (convergence in probability)) and companion `hansen_2022_econometrics :: Definition 6.1`). Moreover, quantifying over all ${\delta \gt 0}$ makes the strict tail condition equivalent to the closed-tail condition $\lim _ {n \to \infty} ℙ[\vert Z _ {n} - c\vert \ge \delta] = 0$ for all ${\delta \gt 0}$, because $ℙ[\vert Z _ {n} - c\vert \gt \delta] \le ℙ[\vert Z _ {n} - c\vert \ge \delta] \le ℙ[\vert Z _ {n} - c\vert \gt \delta / 2]$.

**Note.** Here c is the proposed probability limit and δ is the positive threshold in Definition 7.2. Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 63-67; manuscript p. 151.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L28-L56). Also: [`result_7_3_upper_tail_criterion_convergence_iff_tendstoInMeasure`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L77-L86)
