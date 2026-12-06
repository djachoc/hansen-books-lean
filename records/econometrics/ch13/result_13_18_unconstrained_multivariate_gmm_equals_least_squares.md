[Econometrics: records](../README.md) / [`ch13`](README.md)

### Result (13.18 unconstrained multivariate GMM equals least squares)

**Depends on:** Definition (13.18 multivariate regression GMM formulation)

**Regime.** Deterministic just-identified multivariate regression GMM system with invertible stacked regressor cross-product matrix. No moment condition.

**Delivers.** Algebraic equality of the unconstrained multivariate GMM estimator and multivariate least squares, independent of the weight matrix.

**Statement.**
The solution is

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} Y _ {i}\right)=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} 𝒀\right)=\widehat{\beta} _ {\mathrm{ols}},
$$

the multivariate least squares estimator.

Thus the unconstrained GMM estimator of the multivariate regression model is least squares. The estimator does not depend on the weight matrix since the model is just-identified.

**Proof.**
The GMM estimator $\widehat{\beta} _ {\mathrm{gmm}}$ minimizes $J(\beta)$. Since this is a just-identified model the estimator solves the sample equations

$$
    \overline{𝑿}^{\prime}\left(𝒀-\overline{𝑿} \widehat{\beta} _ {\mathrm{gmm}}\right)=0 .
$$

**Note (addendum).** Mathematical completion: Because $\overline{𝑿}^{\prime}\overline{𝑿} = \sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\bar{X} _ {i} = \mathop{\mathrm{diag}}\nolimits(𝑿 _ {1}^{\prime}𝑿 _ {1}, \dots, 𝑿 _ {m}^{\prime}𝑿 _ {m}) \in ℝ^{\bar{k} \times \bar{k}}$ is block diagonal, invertibility holds if and only if each equation's design matrix $𝑿 _ {j} \in ℝ^{n \times k _ {j}}$ satisfies $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {j}) = k _ {j}$ ($n \ge \max _ {1 \le j \le m}k _ {j}$). Assuming $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {j}) = k _ {j}$ for all $j$ and symmetric $𝑾 \gt 0$, $\widehat{\beta} _ {\mathrm{ols}} = (\overline{𝑿}^{\prime}\overline{𝑿})^{-1}\overline{𝑿}^{\prime}𝒀 = (\widehat{\beta} _ {1,\mathrm{ols}}^{\prime}, \dots, \widehat{\beta} _ {m,\mathrm{ols}}^{\prime})^{\prime}$ gives $J(\widehat{\beta} _ {\mathrm{ols}}) = 0$, while for every $\beta \ne \widehat{\beta} _ {\mathrm{ols}}$, $\overline{𝑿}^{\prime}(𝒀 - \overline{𝑿}\beta) = \overline{𝑿}^{\prime}\overline{𝑿}(\widehat{\beta} _ {\mathrm{ols}} - \beta) \ne 0$ and $𝑾 \gt 0$ imply $J(\beta) \gt 0$. Note why equation-by-equation OLS is optimal here even under cross-equation error correlation: (13.24) imposes only within-equation orthogonality $𝔼[X _ {j}e _ {j}] = 0$ ($\ell = \bar{k}$ just-identified), whereas SUR GLS achieves efficiency gains only when one imposes the stronger cross-equation moment conditions $𝔼[X _ {\ell}e _ {j}] = 0$ ($\ell \ne j$) with distinct regressors across equations ($\ell _ {\mathrm{sur}} \gt \bar{k}$).

**Note.** Section 13.18 writes the just-identified sample moment equations immediately before solving for the multivariate least squares formula. Section 13.18 Multivariate Regression. Source passage: Ch_13/Ch_13.md, lines 541-549; proof lines 535-539; manuscript p. 427.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L3835-L3938)
