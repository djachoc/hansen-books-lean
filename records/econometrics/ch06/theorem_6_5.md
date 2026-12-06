[Econometrics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.5

**Depends on:** Definition 6.2

**Regime.** Independent centered random vectors, positive definite limit of the average covariance and uniformly bounded moments of order 2 + δ for some δ > 0.

**Delivers.** Multivariate normal limit for the scaled row mean, with covariance equal to the limiting average covariance.

**Statement.**
**Theorem 6.5** Suppose $Y _ {n i} \in ℝ^{k}$ are independent but not necessarily identically distributed with expectations $𝔼\left[Y _ {n i}\right]=0$ and variance matrices $𝑽 _ {n i}=$ $𝔼\left[Y _ {n i} Y _ {n i}^{\prime}\right]$. Suppose

$$
    \frac{1}{n} \sum _ {i=1}^{n} 𝑽 _ {n i} \rightarrow 𝑽\gt0
$$

and for some ${\delta\gt0}$

$$
    \sup _ {n, i} 𝔼\left\Vert Y _ {n i}\right\Vert^{2+\delta}\lt\infty . \qquad (6.3)
$$

Then as $n \rightarrow \infty$

$$
    \sqrt{n} \bar{Y} \xrightarrow[d]{ } \mathrm{N}(0, 𝑽) \text {. }
$$

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (omitted Lyapunov reduction to `Theorem 6.4`): Assume for each $n \ge 1$ that $Y _ {n1}, \dots, Y _ {nn}$ are mutually independent Borel-measurable $ℝ^{k}$-valued random vectors ($\bar{Y} = n^{-1}\sum _ {i=1}^{n} Y _ {ni}$) with $𝔼[Y _ {n i}] = 0$ and $B := \sup _ {n \ge 1, 1 \le i \le n} 𝔼\Vert Y _ {ni}\Vert^{2+\delta} \lt \infty$ for some ${\delta \gt 0}$ (so $𝔼\Vert Y _ {ni}\Vert^{2} \le B^{2/(2+\delta)} \lt \infty$ and $𝑽 _ {ni} = 𝔼[Y _ {ni}Y _ {ni}^{\prime}]$ is finite). The strict inequality ${\delta \gt 0}$ in (6.3) cannot be weakened to $\delta = 0$: for independent scalar $Y _ {n i}$ with $ℙ[Y _ {ni} = \pm n] = 1/(2n^{2})$ and $ℙ[Y _ {n i} = 0] = 1 - n^{-2}$ ($1 \le i \le n$), $𝔼[Y _ {n i}] = 0$ and $𝔼[Y _ {n i}^{2}] = 1$ for all $n, i$ (so $n^{-1}\sum _ {i=1}^{n} V _ {ni} = 1 \gt 0$), yet $ℙ[\sqrt{n}\bar{Y} = 0] \ge (1 - n^{-2})^{n} \to 1$ so $\sqrt{n}\bar{Y} \xrightarrow{p} 0 \ne \mathrm{N}(0, 1)$. *Proof*: Set $\overline{𝑽} _ {n} := \sum _ {i=1}^{n} 𝑽 _ {ni}$ and $\widetilde{𝑽} _ {n} := n^{-1}\overline{𝑽} _ {n} \to 𝑽 \gt 0$. By Weyl's eigenvalue inequality, $n^{-1}\nu _ {n}^{2} = \lambda _ {\min}(\widetilde{𝑽} _ {n}) \to \lambda _ {\min}(𝑽) =: \lambda _ {0} \gt 0$, so there exists $N \in ℕ$ such that $\lambda _ {\min}(\widetilde{𝑽} _ {n}) \ge \lambda _ {0}/2 \gt 0$ and $\nu _ {n}^{2} \ge \frac{1}{2}n\lambda _ {0} \gt 0$ for all $n \ge N$. Fix ${\epsilon \gt 0}$; on $\lbrace\Vert Y _ {ni}\Vert^{2} \ge \epsilon\nu _ {n}^{2}\rbrace$ we have $\Vert Y _ {ni}\Vert^{\delta} \ge \epsilon^{\delta/2}\nu _ {n}^{\delta} \gt 0$, giving the everywhere pointwise bound $\Vert Y _ {ni}\Vert^{2}\mathbb{1}\lbrace\Vert Y _ {ni}\Vert^{2} \ge \epsilon\nu _ {n}^{2}\rbrace \le \epsilon^{-\delta/2}\nu _ {n}^{-\delta}\Vert Y _ {ni}\Vert^{2+\delta}$. Summing expectations over $i = 1, \dots, n$ for $n \ge N$ gives $0 \le \nu _ {n}^{-2}\sum _ {i=1}^{n} 𝔼[\Vert Y _ {ni}\Vert^{2}\mathbb{1}\lbrace\Vert Y _ {ni}\Vert^{2} \ge \epsilon\nu _ {n}^{2}\rbrace] \le \epsilon^{-\delta/2}\nu _ {n}^{-(2+\delta)}\sum _ {i=1}^{n} 𝔼\Vert Y _ {ni}\Vert^{2+\delta} \le \epsilon^{-\delta/2}(\frac{1}{2}\lambda _ {0})^{-(1+\delta/2)}Bn^{-\delta/2} \to 0$, verifying (6.2). Applying `Theorem 6.4` with unique symmetric positive definite square roots (Horn and Johnson (2012, Theorem 7.2.6)) gives $Z _ {n} := \overline{𝑽} _ {n}^{-1/2}\sum _ {i=1}^{n} Y _ {ni} = \widetilde{𝑽} _ {n}^{-1/2}(\sqrt{n}\bar{Y}) \xrightarrow{d} Z \sim \mathrm{N}(0, 𝑰 _ {k})$. From $\widetilde{𝑽} _ {n}^{1/2}(\widetilde{𝑽} _ {n}^{1/2} - 𝑽^{1/2}) + (\widetilde{𝑽} _ {n}^{1/2} - 𝑽^{1/2})𝑽^{1/2} = \widetilde{𝑽} _ {n} - 𝑽$, testing on a unit eigenvector of $\widetilde{𝑽} _ {n}^{1/2} - 𝑽^{1/2}$ gives $\Vert\widetilde{𝑽} _ {n}^{1/2} - 𝑽^{1/2}\Vert _ {\mathrm{op}} \le (2\sqrt{\lambda _ {0}/2})^{-1}\Vert\widetilde{𝑽} _ {n} - 𝑽\Vert _ {\mathrm{op}} \to 0$, so the joint limit $(\widetilde{𝑽} _ {n}^{1/2}, Z _ {n}) \xrightarrow{d} (𝑽^{1/2}, Z)$ (Slutsky, `hansen_2022_probabilitystatistics :: Theorem 8.7`) and `Theorem 6.7` applied to the continuous map $(𝑨, z) \mapsto 𝑨z$ yield $\sqrt{n}\bar{Y} = \widetilde{𝑽} _ {n}^{1/2}Z _ {n} \xrightarrow{d} 𝑽^{1/2}Z \sim \mathrm{N}(0, 𝑽)$ (projecting onto `hansen_2022_probabilitystatistics :: Theorem 9.2` via Cramér–Wold also extends the result to singular $𝑽 \ge 0$; see `hansen_2022_probabilitystatistics :: Theorem 9.4`).

**Note.** The bar denotes the sample mean, as in Section 6.3, here applied to the observations in row n. Section 6.4 Central Limit Theorem. Source passage: Ch_06/Ch_06.md, lines 67-83; manuscript p. 158.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L292-L338)
