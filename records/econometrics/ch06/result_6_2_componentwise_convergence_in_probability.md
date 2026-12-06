[Econometrics: records](../README.md) / [`ch06`](README.md)

### Result (6.2 componentwise convergence in probability)

**Depends on:** Definition 6.1

**Regime.** Random vectors of fixed dimension in Definition 6.1. No moment condition.

**Delivers.** Equivalence of vector convergence in probability and convergence in probability of every coordinate.

**Statement.**
The above definition treats random variables and random vectors simultaneously using the vector norm. It is useful to know that for a random vector, (6.1) holds if and only if each element in the vector converges in probability to its limit.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\Vert Z _ {n}-Z\right\Vert \leq \delta\right]=1 . \qquad (6.1)
$$

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (omitted proof of componentwise equivalence): Fix a finite dimension $k \ge 1$ and let $Z _ {n} = (Z _ {n,1}, \dots, Z _ {n,k})^{\prime}$ and $Z = (Z _ {1}, \dots, Z _ {k})^{\prime}$ be Borel-measurable $ℝ^{k}$-valued random vectors on a common probability space $(\Omega, ℱ, ℙ)$ (or on $(\Omega _ {n}, ℱ _ {n}, ℙ _ {n})$ when $Z \in ℝ^{k}$ is deterministic), equipped with $\Vert x\Vert = (\sum _ {j=1}^{k} x _ {j}^{2})^{1/2}$ (cf. `hansen_2022_probabilitystatistics :: Definition (7.9 vector convergence in probability)`). ($\implies$) Suppose (6.1) holds, and fix $j \in \lbrace1, \dots, k\rbrace$ and ${\delta \gt 0}$. Since $\vert Z _ {n,j} - Z _ {j}\vert \le \Vert Z _ {n} - Z\Vert$ pointwise, $\lbrace\Vert Z _ {n} - Z\Vert \le \delta\rbrace \subseteq \lbrace\vert Z _ {n,j} - Z _ {j}\vert \le \delta\rbrace$, so $1 \ge ℙ[\vert Z _ {n,j} - Z _ {j}\vert \le \delta] \ge ℙ[\Vert Z _ {n} - Z\Vert \le \delta] \to 1$, giving $Z _ {n,j} \xrightarrow{p} Z _ {j}$. ($\Longleftarrow$) Conversely, suppose $Z _ {n,j} \xrightarrow{p} Z _ {j}$ for every $j = 1, \dots, k$, and fix ${\delta \gt 0}$. If $\vert Z _ {n,j} - Z _ {j}\vert \le \delta / \sqrt{k}$ for all $j = 1, \dots, k$, then $\Vert Z _ {n} - Z\Vert = (\sum _ {j=1}^{k} \vert Z _ {n,j} - Z _ {j}\vert^{2})^{1/2} \le \delta$; taking complements and applying finite subadditivity yields $0 \le 1 - ℙ[\Vert Z _ {n} - Z\Vert \le \delta] = ℙ[\Vert Z _ {n} - Z\Vert \gt \delta] \le \sum _ {j=1}^{k} ℙ[\vert Z _ {n,j} - Z _ {j}\vert \gt \delta / \sqrt{k}] = \sum _ {j=1}^{k}(1 - ℙ[\vert Z _ {n,j} - Z _ {j}\vert \le \delta / \sqrt{k}]) \to 0$, establishing (6.1). Fixed dimension $k$ is essential: for growing dimension $k _ {n} = n$, deterministic $Z _ {n} = n^{-1/2}(1, \dots, 1)^{\prime} \in ℝ^{n}$ satisfies $\vert Z _ {n,j}\vert = n^{-1/2} \to 0$ in every coordinate while $\Vert Z _ {n}\Vert = 1 \not\to 0$.

**Note.** Section 6.2 Modes of Convergence. Source passage: Ch_06/Ch_06.md, lines 20-20; manuscript p. 156.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L48-L62)
