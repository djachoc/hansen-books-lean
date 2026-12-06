[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Result (6.17 cumulants of the normalized sample mean)

**Depends on:** Definition (6.17 normalized sample mean), Definition 6.1, Definition (2.24 cumulant generating function), Definition (2.24 cumulants)

**Regime.** i.i.d. observations centered at zero, using the cumulant generating function and its rth derivative at zero.

**Delivers.** Scaling law for cumulants of the normalized sum.

**Statement.**
Rescaling, we find that the $r^{t h}$ cumulant of $Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right)$ is $\kappa _ {r} / n^{r / 2-1}$.

**Proof.**
For higher moments we can make similar direct yet tedious calculations. A simpler though less intuitive method calculates the moments of $Z _ {n}$ using the cumulant generating function $K(t)=\log (M(t))$ where $M(t)$ is the moment generating function of $X$ (see Section 2.24). Since the observations are independent, the cumulant generating function of $S _ {n}=\sum _ {i=1}^{n} X _ {i}$ is $\log \left(M(t)^{n}\right)=n K(t)$.
It follows that the $r^{t h}$ cumulant of $S _ {n}$ is $n K^{(r)}(0)=n \kappa _ {r}$ where $\kappa _ {r}=K^{(r)}(0)$ is the $r^{t h}$ cumulant of $X$.

**Note (addendum).** Mathematical completion: Two qualifications are essential: (1) *Order restriction* $r \ge 2$ *when* ${\mu \ne 0}$: By `Result (2.24 cumulants and central moments)`, $\kappa _ {1} = 𝔼[X] = \mu$, whereas $Z _ {n} = \sqrt{n}(\bar{X} _ {n} - \mu)$ is centered, so its first cumulant is always $\kappa _ {1}(Z _ {n}) = 𝔼[Z _ {n}] = 0$ (which disagrees with $\kappa _ {1}/n^{1/2-1} = \sqrt{n}\mu$ whenever ${\mu \ne 0}$). For general $\mu \in ℝ$, write $Z _ {n} = n^{-1/2}\sum _ {i=1}^{n}(X _ {i} - \mu)$; shifting by $-\mu$ subtracts $\mu t$ from the cumulant generating function, so $\kappa _ {1}(X - \mu) = 0$ while cumulants of every integer order $r \ge 2$ are shift-invariant ($\kappa _ {r}(X - \mu) = \kappa _ {r}$), yielding $\kappa _ {1}(Z _ {n}) = 0$ and $\kappa _ {r}(Z _ {n}) = \kappa _ {r}/n^{r/2-1}$ for all $r \ge 2$. (2) *Sharp moment condition* $𝔼\vert X\vert^{r} \lt \infty$ *without assuming an MGF*: The printed proof assumes $M(t) = 𝔼[e^{tX}] \lt \infty$ on an open interval around ${0}$, which fails for heavy-tailed laws with finite $r\text{th}$ moment (e.g., Student $t _ {\nu}$ with $\nu \gt r$, `Result (3.14 Student t moments)`). Assuming only $n \ge 1$ and $𝔼\vert X\vert^{r} \lt \infty$ ($r \ge 2$), Bass (2024, Proposition 21.43) (cf. Davidson (1994, Theorem 11.4) and Davidson (1994, Corollary 11.5)) implies that the centered characteristic function $\varphi(t) = 𝔼[e^{it(X - \mu)}]$ belongs to $C^{r}(ℝ)$ with $\varphi(0) = 1$, hence is nonzero on $(-\delta, \delta)$ for some ${\delta \gt 0}$; setting $\Psi(t) = \log\varphi(t) \in C^{r}((-\delta, \delta))$ defines $\kappa _ {m}(X - \mu) = (-i)^{m}\Psi^{(m)}(0)$ ($1 \le m \le r$), and mutual independence (Bass (2024, Proposition 21.38)) yields $\Psi _ {Z _ {n}}(t) = n\Psi(n^{-1/2}t)$ on $(-\sqrt{n}\delta, \sqrt{n}\delta)$; differentiating $m$ times at $t = 0$ proves $\kappa _ {m}(Z _ {n}) = \kappa _ {m}/n^{m/2-1}$ for $2 \le m \le r$.

**Note.** The preceding sentences factor the moment generating function of the independent sum and differentiate its logarithm. The central-moment calculation in this section uses centered observations. Section 2.24 supplies the definition of the cumulants. Section 6.17 Higher Moments of Sample Mean. Source passage: Ch_06/Ch_06.md, lines 704-704; proof lines 702-703; manuscript p. 143.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L468-L538). Also: [`result_6_17_cumulants_normalized_sample_mean_memLp`](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1495-L1582)
