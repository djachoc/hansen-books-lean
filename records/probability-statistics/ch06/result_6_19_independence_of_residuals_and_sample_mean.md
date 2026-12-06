[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Result (6.19 independence of residuals and sample mean)

**Depends on:** Definition (6.18 normal sampling model), Definition (6.19 residuals), Theorem 6.1, Theorem 6.3

**Regime.** i.i.d. normal observations.

**Delivers.** Independence of the sample mean and functions of the residual vector.

**Statement.**
Since $\widehat{e} _ {i}$ and $\bar{X} _ {n}$ are jointly normal this means they are independent.
This means that any function of the residuals (including the variance estimator) is independent of $\bar{X} _ {n}$.

**Proof.**
Since the residuals are a linear function of the normal vector $X=\left(X _ {1}, X _ {2}, \ldots, X _ {n}\right)^{\prime}$, they are also normally distributed. They are mean zero since

$$
    𝔼\left[\widehat{e} _ {i}\right]=𝔼\left[X _ {i}\right]-𝔼\left[\bar{X} _ {n}\right]=\mu-\mu=0 .
$$

Their covariance with $\bar{X} _ {n}$ is zero, since

$$
    \begin{aligned}
    \mathop{\mathrm{cov}}\nolimits\left(\widehat{e} _ {i}, \bar{X} _ {n}\right) & =𝔼\left[\widehat{e} _ {i}\left(\bar{X} _ {n}-\mu\right)\right] \cr
    & =𝔼\left[\left(X _ {i}-\mu\right)\left(\bar{X} _ {n}-\mu\right)\right]-𝔼\left[\left(\bar{X} _ {n}-\mu\right)^{2}\right] \cr
    & =\frac{\sigma^{2}}{n}-\frac{\sigma^{2}}{n}=0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Two subtle gaps in the printed proof must be filled to deduce that *joint* functions of the entire residual vector $\widehat{e} = (\widehat{e} _ {1}, \dots, \widehat{e} _ {n})^{\prime}$ (such as $s^{2} = \frac{1}{n - 1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2}$) are independent of $\bar{X} _ {n}$ (companion `hansen_2022_econometrics :: Theorem 5.6`): (1) *Vector joint normality vs. coordinatewise independence, and singular covariance*: Pairwise independence of each scalar $\widehat{e} _ {i}$ with $\bar{X} _ {n}$ does not by itself imply independence of the vector $\widehat{e}$ from $\bar{X} _ {n}$, and Theorem 5.13's joint-density proof cannot be applied directly to $(\widehat{e}^{\prime}, \bar{X} _ {n})^{\prime}$ because $\sum _ {i=1}^{n}\widehat{e} _ {i} = 0$ makes $\Sigma _ {\widehat{e}} = \sigma^{2}𝑴$ singular ($\mathop{\mathrm{rank}}\nolimits(𝑴) = n - 1$). Instead, since $X = (X _ {1}, \dots, X _ {n})^{\prime} \sim \mathrm{N}(\mu 𝟏 _ {n}, \sigma^{2}𝑰 _ {n})$ ($n \ge 1$, $\sigma^{2} \ge 0$) and $(\widehat{e}^{\prime}, \bar{X} _ {n})^{\prime}$ is the linear image of $X$ under $[𝑴;\thinspace \frac{1}{n}𝟏 _ {n}^{\prime}]$ with cross-covariance $\sigma^{2}𝑴(\frac{1}{n}𝟏 _ {n}) = 𝟎$, for every $s \in ℝ^{n}$ and $t \in ℝ$ the joint MGF factors as $𝔼[\exp(s^{\prime}\widehat{e} + t\bar{X} _ {n})] = 𝔼[\exp((𝑴s + \frac{t}{n}𝟏 _ {n})^{\prime}X)] = \exp(t\mu + \frac{1}{2}\sigma^{2}s^{\prime}𝑴s + \frac{1}{2}\frac{\sigma^{2}}{n}t^{2}) = 𝔼[\exp(s^{\prime}\widehat{e})]\thinspace 𝔼[\exp(t\bar{X} _ {n})]$ because $(𝑴s)^{\prime}𝟏 _ {n} = 0$, proving $\widehat{e} \perp \bar{X} _ {n}$ (equivalently, for $n \ge 2$ and $\sigma^{2} \gt 0$, by the spectral theorem of Horn and Johnson (2012, Theorem 4.1.5) and Gupta and Nagar (1999, Theorem 3.3.6), an orthogonal Helmert matrix $𝑯 = [n^{-1/2}𝟏 _ {n},\thinspace 𝑯 _ {2}^{\prime}]^{\prime}$ with $𝑯 _ {2}𝟏 _ {n} = 𝟎$ and $𝑯 _ {2}𝑯 _ {2}^{\prime} = 𝑰 _ {n-1}$ maps $X$ to independent components $\sqrt{n}\bar{X} _ {n}$ and $W _ {2} = 𝑯 _ {2}X$ by Theorem 5.13, with $\widehat{e} = 𝑯 _ {2}^{\prime}W _ {2}$). (2) *Measurability and Gaussian characterization*: Any Borel-measurable function $h : ℝ^{n} \to ℝ^{k}$ of $\widehat{e}$ is $\sigma(\widehat{e})$-measurable and hence independent of $\bar{X} _ {n}$ (Bass (2024, Definition (independent sigma-fields))); conversely, by Lukacs (1942), among all i.i.d. laws with $n \ge 2$ and $0 \lt \sigma^{2} \lt \infty$, independence $\bar{X} _ {n} \perp s^{2}$ holds *only* for the normal distribution.

**Note.** The section establishes joint normality and calculates the covariance of each residual with the mean. Section 6.19 Normal Residuals. Source passage: Ch_06/Ch_06.md, lines 773-774; proof lines 757-771; manuscript p. 144.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (5) Lukacs, Eugene (1942): “A characterization of the normal distribution,” *The Annals of Mathematical Statistics*, 13, 91-93. · [DOI 10.1214/aoms/1177731647](https://doi.org/10.1214/aoms/1177731647)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1151-L1202)
