[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition A.6

**Depends on:** Definition A.2, Definition A.5

**Statement.**
**Definition A.6** The series $S _ {n}$ is **convergent** if it has a finite limit as $n \rightarrow \infty$, thus $S _ {n} \rightarrow S\lt\infty$.

**Note (addendum).** Mathematical completion: Here $\text{"}S _ {n} \to S \lt \infty$\" requires the partial sums $S _ {n} = \sum _ {i=1}^{n} a _ {i}$ (`Definition A.5`) to converge to a *finite* real (or complex) limit $S \in ℝ$, i.e., $\vert S\vert \lt \infty$ (`HasSum` / `Summable` in `Mathlib`, excluding $S = -\infty$ as well as $S = +\infty$). A necessary condition for series convergence is $\lim _ {n \to \infty} a _ {n} = 0$ (`Summable.tendsto_atTop_zero` in `Mathlib`; Rudin (1976, Theorem 3.23)), since $a _ {n} = S _ {n} - S _ {n-1} \to S - S = 0$; this condition is not sufficient, as the harmonic series $S _ {n} = \sum _ {i=1}^{n} i^{-1}$ has $i^{-1} \to 0$ yet diverges to $+\infty$ because $S _ {2^{m}} = 1 + \sum _ {k=1}^{m} \sum _ {i=2^{k-1}+1}^{2^{k}} i^{-1} \ge 1 + m/2$.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 33-33; manuscript p. 372.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
