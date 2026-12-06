[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.2

**Depends on:** Definition (11.2 multivariate sample mean), Theorem 11.1

**Regime.** i.i.d. observations with finite second moment and unbiasedness over all finite-variance distributions.

**Delivers.** Minimum variance of the sample mean among all unbiased estimators of the population mean.

**Statement.**
**Theorem 11.2** Assume $𝔼\left[X^{2}\right]\lt\infty$. The sample mean $\widehat{\mu}=n^{-1} \sum _ {i=1}^{n} X _ {i}$ has the lowest variance among all unbiased estimators of $\mu$.

**Proof.**
Recall that the sample mean $\widehat{\mu}=n^{-1} \sum _ {i=1}^{n} X _ {i}$ is unbiased and has variance $\mathop{\mathrm{var}}\nolimits[\widehat{\mu}]=\sigma^{2} / n$. Combined with Theorem 11.1 we deduce that no unbiased estimator (including both linear and nonlinear estimators) can have a lower variance than the sample mean.

**Note (addendum).** Mathematical completion: Inheriting the hypothesis of Theorem 11.1, $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) are i.i.d. from $P \in 𝒫 _ {2} = \lbrace Q : 𝔼 _ {Q}[X^{2}] \lt \infty\rbrace$, and "all unbiased estimators of $\mu$" means the nonparametric class $𝒰 _ {2}$ of Borel-measurable estimators $\widetilde{\mu}(X _ {1}, \dots, X _ {n})$ satisfying $𝔼 _ {Q^{\otimes n}}[\widetilde{\mu}] = 𝔼 _ {Q}[X]$ for every $Q \in 𝒫 _ {2}$ (unlike the Gauss-Markov BLUE restriction to linear combinations in Theorem 6.6). Without requiring unbiasedness over all of $𝒫 _ {2}$, the literal claim fails: at a single distribution $P$ with mean $\mu _ {0}$ and $\sigma^{2} \gt 0$, the constant $\widetilde{\mu} \equiv \mu _ {0}$ is unbiased at $P$ with variance $0 \lt \sigma^{2}/n$, and even over the parametric location family $\mathop{\mathrm{Uniform}}\nolimits([\mu - 1, \mu + 1])$ ($\mu \in ℝ$), the midrange $\frac{1}{2}(X _ {(1)} + X _ {(n)})$ is unbiased for all $\mu$ with variance $\frac{2}{(n+1)(n+2)} \lt \frac{1}{3n} = \frac{\sigma^{2}}{n}$ for every $n \ge 3$. Furthermore, $\widehat{\mu} = \bar{X} _ {n}$ is $P^{\otimes n}$-almost surely the *unique* minimum-variance estimator in $𝒰 _ {2}$ (cf. Halmos (1946, Theorem 1)): if $\widetilde{\mu} \in 𝒰 _ {2}$ achieves $\mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu}] = \sigma^{2}/n$ at $P \in 𝒫 _ {2}$, then for every $t \in ℝ$ the affine combination $\bar{X} _ {n} + t(\widetilde{\mu} - \bar{X} _ {n}) \in 𝒰 _ {2}$ satisfies Theorem 11.1 at $P$, giving $\frac{\sigma^{2}}{n} + 2t\mathop{\mathrm{cov}}\nolimits _ {P}(\bar{X} _ {n}, \widetilde{\mu} - \bar{X} _ {n}) + t^{2}\mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu} - \bar{X} _ {n}] \ge \frac{\sigma^{2}}{n}$ for all $t \in ℝ$, which forces $\mathop{\mathrm{cov}}\nolimits _ {P}(\bar{X} _ {n}, \widetilde{\mu} - \bar{X} _ {n}) = 0$, whence $\mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu} - \bar{X} _ {n}] = \mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu}] - \mathop{\mathrm{var}}\nolimits _ {P}[\bar{X} _ {n}] = 0$ and $\widetilde{\mu} = \bar{X} _ {n}$ $P^{\otimes n}$-almost surely.

**Note.** The paragraph immediately preceding the theorem combines the sample mean’s variance with the bound in Theorem 11.1. Section 11.6 Best Unbiased Estimation. Source passage: Ch_11/Ch_11.md, lines 430-430; proof lines 428-428; manuscript p. 231.

**Note (references).** (1) Halmos, Paul R. (1946): “The theory of unbiased estimation,” *The Annals of Mathematical Statistics*, 17, 34-43. · [DOI 10.1214/aoms/1177731020](https://doi.org/10.1214/aoms/1177731020)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L1200-L1248)
