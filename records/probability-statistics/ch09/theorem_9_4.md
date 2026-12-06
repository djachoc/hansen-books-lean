[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.4

**Depends on:** Theorem 9.2, Theorem 4.19, Theorem 8.4

**Regime.** Independent centered vectors with uniformly bounded moments of order 2 + delta and average covariance converging to a positive definite matrix, as printed.

**Delivers.** Multivariate normal weak limit of the sample mean scaled by the square root of n.

**Statement.**
**Theorem 9.4** Suppose $X _ {n i} \in ℝ^{k}$ are independent but not necessarily identically distributed with expectations $𝔼\left[X _ {n i}\right]=0$ and covariance matrices $\Sigma _ {n i}=𝔼\left[X _ {n i} X _ {n i}^{\prime}\right]$. Set $\bar{\Sigma} _ {n}=n^{-1} \sum _ {i=1}^{n} \Sigma _ {n i}$. Suppose

$$
    \bar{\Sigma} _ {n} \rightarrow \Sigma\gt0
$$

and for some ${\delta\gt0}$

$$
    \sup _ {n, i} 𝔼\left\Vert X _ {n i}\right\Vert^{2+\delta}\lt\infty . \qquad (9.7)
$$

Then as $n \rightarrow \infty$

$$
    \sqrt{n} \bar{X} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma) .
$$

**Referenced equations:**

$$
    \sup _ {n, i} 𝔼\left\vert X _ {n i}\right\vert^{2+\delta}\lt\infty . \qquad (9.3)
$$

$$
    \frac{\bar{\sigma} _ {n}^{2}}{n}=n^{-1} \sum _ {i=1}^{n} \sigma _ {n i}^{2} \rightarrow \sigma^{2}\lt\infty . \qquad (9.5)
$$

**Proof.**
Set $\lambda \in ℝ^{k}$ with $\lambda^{\prime} \lambda=1$ and define $U _ {n i}=\lambda^{\prime} X _ {n i}$. Using the Schwarz inequality (Theorem 4.19) and Assumption (9.7) we obtain

$$
    \sup _ {n, i} 𝔼\left\vert U _ {n i}\right\vert^{2+\delta}=\sup _ {n, i} 𝔼\left\vert\lambda^{\prime} X _ {n i}\right\vert^{2+\delta} \leq\Vert\lambda\Vert^{2+\delta} \sup _ {n, i} 𝔼\left\Vert X _ {n i}\right\Vert^{2+\delta}=\sup _ {n, i} 𝔼\left\Vert X _ {n i}\right\Vert^{2+\delta}\lt\infty
$$

which is (9.3). Notice that

$$
    \frac{1}{n} \sum _ {i=1}^{n} 𝔼\left[U _ {n i}^{2}\right]=\lambda^{\prime} \frac{1}{n} \sum _ {i=1}^{n} \Sigma _ {n i} \lambda=\lambda^{\prime} \bar{\Sigma} _ {n} \lambda \rightarrow \lambda^{\prime} \Sigma \lambda
$$

which is (9.5). Since the $U _ {n i}$ are independent, by Theorem 8.5,

$$
    \lambda^{\prime} \sqrt{n} \bar{X} _ {n}=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} U _ {n i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \lambda^{\prime} \Sigma \lambda\right)=\lambda^{\prime} Z
$$

where $Z \sim \mathrm{\nobreakspace N}(0, \Sigma)$. Since this holds for all $\lambda$, the conditions of Theorem 8.4 are satisfied and we deduce that

$$
    \sqrt{n}\bar{X} _ {n} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma)
$$

as stated.

**Note (printed slip).** The proof cites Theorem 8.5, which assumes i.i.d. observations. The preceding two displays check the heterogeneous scalar hypotheses of Theorem 9.2.

**Note (addendum).** The statement prints $\bar{\Sigma} _ n \to \Sigma \gt 0$ (strictly positive definite), whereas the paragraph immediately following Theorem 9.4 in the text notes that $\Sigma$ may be singular (${\Sigma \geq 0}$), and the Cramér–Wold proof via Theorem 9.2 holds for positive semidefinite ${\Sigma \geq 0}$.

**Note (addendum).** Mathematical completion ($\text{singular-}\Sigma$ statement fix, cross-reference correction, and uncentered extension): Three points clarify the statement and proof (cf. `hansen_2022_econometrics :: Theorem 6.5`): (1) *Allowing singular* ${\Sigma \ge 0}$: Line 114 prints $\bar{\Sigma} _ {n} \to \Sigma \gt 0$, contradicting line 129's explicit remark that Theorem 9.4 'allows the covariance matrix $\Sigma$ to be singular'; the operative hypothesis used in the proof is simply entrywise convergence $\bar{\Sigma} _ {n} \to \Sigma \in ℝ^{k \times k}$ (finite), because each $\Sigma _ {ni} = 𝔼[X _ {ni}X _ {ni}'] \ge 0$ is symmetric positive semidefinite (finite by (9.7) and Theorem 2.11) and limits of positive semidefinite matrices are automatically symmetric positive semidefinite, ${\Sigma \ge 0}$ (Horn and Johnson (2012, Observation 7.1.9), interpreting singular $\mathrm{N}(0, \Sigma)$ via Theorem 5.14 and Theorem 5.15). (2) *Proof cross-reference and scaling*: In the conclusion, $\bar{X}$ denotes $\bar{X} _ {n} = n^{-1}\sum _ {i=1}^{n} X _ {ni}$ for row-wise mutually independent $X _ {n1}, \dots, X _ {nn}$; in line 525, the proof cites Theorem 8.5 (i.i.d. multivariate CLT) where Theorem 9.2 (heterogeneous scalar CLT, covering both $\lambda'\Sigma\lambda \gt 0$ and $\lambda'\Sigma\lambda = 0$) is intended! Specifically, for $\lambda = 0$, $\lambda'\sqrt{n}\bar{X} _ {n} = 0 \xrightarrow{d} 0 = \lambda'Z$; for ${\lambda \ne 0}$, setting $\tilde{\lambda} := \lambda/\Vert\lambda\Vert$ gives $\sup _ {n,i} 𝔼\vert\tilde{\lambda}'X _ {ni}\vert^{2+\delta} \le \sup _ {n,i} 𝔼\Vert X _ {ni}\Vert^{2+\delta} \lt \infty$ (Theorem 4.19) and $n^{-1}\sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits[\tilde{\lambda}'X _ {ni}] = \tilde{\lambda}'\bar{\Sigma} _ {n}\tilde{\lambda} \to \tilde{\lambda}'\Sigma\tilde{\lambda} \ge 0$, so Theorem 9.2 gives $\tilde{\lambda}'\sqrt{n}\bar{X} _ {n} \xrightarrow{d} \mathrm{N}(0, \tilde{\lambda}'\Sigma\tilde{\lambda})$, multiplying by $\Vert\lambda\Vert$ gives $\lambda'\sqrt{n}\bar{X} _ {n} \xrightarrow{d} \mathrm{N}(0, \lambda'\Sigma\lambda) \stackrel{d}{=} \lambda'Z$ for all $\lambda \in ℝ^{k}$, and Theorem 8.4 yields $\sqrt{n}\bar{X} _ {n} \xrightarrow{d} \mathrm{N}(0, \Sigma)$. (3) *General means*: If $\mu _ {ni} := 𝔼[X _ {ni}] \ne 0$, applying the theorem to $X _ {ni} - \mu _ {ni}$ with $\Sigma _ {ni} = \mathop{\mathrm{var}}\nolimits[X _ {ni}]$ (using $\Vert X _ {ni} - \mu _ {ni}\Vert \le \Vert X _ {ni}\Vert + \Vert\mu _ {ni}\Vert$ from Theorem 4.20 and $\Vert\mu _ {ni}\Vert \le 𝔼\Vert X _ {ni}\Vert$ so $\sup _ {n,i} 𝔼\Vert X _ {ni} - \mu _ {ni}\Vert^{2+\delta} \le 2^{2+\delta}\sup _ {n,i} 𝔼\Vert X _ {ni}\Vert^{2+\delta} \lt \infty$) yields $\sqrt{n}(\bar{X} _ {n} - 𝔼[\bar{X} _ {n}]) \xrightarrow{d} \mathrm{N}(0, \Sigma)$.

**Note.** Section 9.3 Multivariate Heterogeneous CLTs. Source passage: Ch_09/Ch_09.md, lines 111-127; proof lines 513-537; manuscript p. 181.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L1280-L1414). Also: [`theorem_9_4_of_tendsto`](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L1416-L1467), [`theorem_9_4_centered`](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L1469-L1595)
