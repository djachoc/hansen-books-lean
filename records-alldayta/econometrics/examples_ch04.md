# Econometrics: Least Squares Regression, examples

Records of *Econometrics* by Bruce E. Hansen (Princeton University Press, 2022). They follow the manuscript that the author made public, dated 7 September 2021: theorem, equation, exercise and page numbers are the manuscript's and can differ from the printed book.

### Example (4.7 single dummy regressor)

**Depends on:** Assumption 4.1

**Statement.**
Indeed, it is not obvious if $\widehat{\beta}$ has a finite expectation or variance. Take the case of a single dummy variable regressor $D_{i}$ with no intercept. Assume $\mathbb{P}\left[D_{i}=1\right]=p<1$. Then

$$
    \widehat{\beta}=\frac{\sum_{i=1}^{n} D_{i} Y_{i}}{\sum_{i=1}^{n} D_{i}}
$$

is well defined if $\sum_{i=1}^{n} D_{i}>0$. However, $\mathbb{P}\left[\sum_{i=1}^{n} D_{i}=0\right]=(1-p)^{n}>0$. This means that with positive (but small) probability $\widehat{\beta}$ does not exist. Consequently $\widehat{\beta}$ has no finite moments! We ignore this complication in practice but it does pose a conundrum for theory. This existence problem arises whenever there are discrete regressors.

**Note (addendum).** Mathematical completion: Requires $0 < p = \mathbb{P}[D_{i} = 1] < 1$ (if $p = 1$, $\mathbb{P}[\sum_{i=1}^{n}D_{i} = 0] = 0$ and $\widehat{\beta} = \bar{Y}$; if $p = 0$, $\sum_{i=1}^{n}D_{i} = 0$ a.s.). Under `Assumption 4.1` with ${0} < p < 1$, $\sum_{i=1}^{n}D_{i} \sim \mathrm{Binomial}(n, p)$ assigns positive mass $(1 - p)^{n} > 0$ to the rank-deficient event $\{\boldsymbol{X}'\boldsymbol{X} = 0\}$, where $\widehat{\beta} = 0/0$ is undefined in $\mathbb{R}$ so unconditional Lebesgue moments $\mathbb{E}\vert\widehat{\beta}\vert^{r}$ do not exist; however, restricting to the positive-probability full-rank event $\mathcal{E}_{n} = \{\sum_{i=1}^{n}D_{i} > 0\}$ ($\mathbb{P}(\mathcal{E}_{n}) = 1 - (1 - p)^{n} > 0$), if $\mathbb{E}[Y_{i} \mid D_{i} = 1] = \beta$ and $\mathbb{E}[Y_{i}^{2} \mid D_{i} = 1] = \beta^{2} + \sigma_{1}^{2} < \infty$, then $\mathbb{E}[\widehat{\beta} \mid \mathcal{E}_{n}] = \beta$ and $\operatorname{var}[\widehat{\beta} \mid \mathcal{E}_{n}] = \sigma_{1}^{2}\,\mathbb{E}\bigl[(\sum_{i=1}^{n}D_{i})^{-1} \mid \sum_{i=1}^{n}D_{i} > 0\bigr] < \infty$ are completely well-defined and finite!

**Note.** Section 4.7 Unconditional Moments. Source passage: Ch_04/Ch_04.md, lines 299-305; manuscript p. 103.

---

### Example (4.8 tilted auxiliary density)

**Depends on:** none

**Statement.**
To illustrate, take the case $X=1$. Figure 4.1 displays an example density $f(y)=(3 / 4)\left(1-y^{2}\right)$ on [-1, 1] with auxiliary density $f_{\beta}(y)=f(y)(1+y)$. We can see how the auxiliary density is a tilted version of the original density $f(y)$.

*[Figure 4.1: image not reproduced; see manuscript p. 106.]*
Figure 4.1: Original and Auxiliary Density

In Figure 4.1, the means of the two densities are indicated by the arrows to the x-axis. In this example we can see how the auxiliary density has a larger expected value, because the density has been tilted to the right.

**Note (addendum).** Mathematical completion: For $f(y) = \frac{3}{4}(1 - y^{2})\mathbb{1}_{[-1,1]}(y)$, direct integration gives $\int_{-1}^{1}f(y)\,dy = \frac{3}{4}\bigl[y - \frac{y^{3}}{3}\bigr]_{-1}^{1} = 1$, $\mathbb{E}_{0}[Y] = 0$, and $\sigma^{2} = \int_{-1}^{1}y^{2}\cdot\frac{3}{4}(1 - y^{2})\,dy = \frac{3}{2}\bigl(\frac{1}{3} - \frac{1}{5}\bigr) = \frac{1}{5}$. Consequently, (4.15) reads $f_{\beta}(y) = f(y)(1 + 5\beta y)$ for $\beta \in (-\frac{1}{5}, \frac{1}{5})$, and the illustrated formula $f_{\beta}(y) = f(y)(1 + y)$ evaluates the upper boundary $\beta = \sigma^{2} = \frac{1}{5} = 0.2$, shifting the mean from $\mathbb{E}_{0}[Y] = 0$ to $\mathbb{E}_{1/5}[Y] = \frac{1}{5}$ while changing the variance from $\sigma^{2} = \frac{1}{5} = 0.20$ to $\operatorname{var}_{1/5}[Y] = \int_{-1}^{1}y^{2}f(y)(1 + y)\,dy - \bigl(\frac{1}{5}\bigr)^{2} = \frac{1}{5} - \frac{1}{25} = \frac{4}{25} = 0.16 \ne \sigma^{2}$.

**Note.** The arrows in Figure 4.1 locate the means of the original and tilted densities. Section 4.8 Gauss-Markov Theorem. Source passage: Ch_04/Ch_04.md, lines 431-434, 444-444; manuscript p. 106-107.

---

### Example (4.13 heteroskedastic variance and kurtosis)

**Depends on:** Definition (4.13 homoskedastic covariance matrix estimator), Theorem 4.2

**Statement.**
If the estimator (4.35) is used but the regression error is heteroskedastic it is possible for $\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{0}$ to be quite biased for the correct covariance matrix $\boldsymbol{V}_{\widehat{\beta}}=\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\boldsymbol{X}^{\prime} \boldsymbol{D} \boldsymbol{X}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}$. For example, suppose $k=1$ and $\sigma_{i}^{2}=X_{i}^{2}$ with $\mathbb{E}[X]=0$. The ratio of the true variance of the least squares estimator to the expectation of the variance estimator is

$$
    \frac{\boldsymbol{V}_{\widehat{\beta}}}{\mathbb{E}\left[\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{0} \mid \boldsymbol{X}\right]}=\frac{\sum_{i=1}^{n} X_{i}^{4}}{\sigma^{2} \sum_{i=1}^{n} X_{i}^{2}} \simeq \frac{\mathbb{E}\left[X^{4}\right]}{\left(\mathbb{E}\left[X^{2}\right]\right)^{2}} \stackrel{\text { def }}{=} \kappa .
$$

(Notice that we use the fact that $\sigma_{i}^{2}=X_{i}^{2}$ implies $\sigma^{2}=\mathbb{E}\left[\sigma_{i}^{2}\right]=\mathbb{E}\left[X^{2}\right]$.) The constant $\kappa$ is the standardized fourth moment (or kurtosis) of the regressor $X$ and can be any number greater than one. For example, if $X \sim \mathrm{~N}\left(0, \sigma^{2}\right)$ then $\kappa=3$, so the true variance $\boldsymbol{V}_{\widehat{\beta}}$ is three times larger than the expected homoskedastic estimator $\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{0}$. But $\kappa$ can be much larger. Take, for example, the variable *wage* in the CPS data set. It satisfies $\kappa=30$ so that if the conditional variance equals $\sigma_{i}^{2}=X_{i}^{2}$ then the true variance $\boldsymbol{V}_{\widehat{\beta}}$ is 30 times larger than the expected homoskedastic estimator $\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{0}$. While this is an extreme case the point is that the classic covariance matrix estimator (4.35) may be quite biased when the homoskedasticity assumption fails.

**Referenced equations:**

$$
    \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{0}=\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} s^{2} . \tag{4.35}
$$

**Note (addendum).** The first equality in the displayed ratio is only approximate. By (4.35) the expectation in the denominator equals (X′X)⁻¹ E[s² &#124; X], and under the example's heteroskedasticity E[s² &#124; X] = (n − k)⁻¹ Σ (1 − h_ii) σ_i² (from (4.30)), which is not σ²; the display writes σ² in its place. The large-sample conclusion that the ratio is approximately κ is unaffected.

**Note (addendum).** Mathematical completion: Assume i.i.d. draws (`Assumption 4.1`, `Assumption 4.2`) with $n \ge 2$, $k = 1$, $\mathbb{E}[X_{i}] = 0$, $0 < \mathbb{E}[X_{i}^{4}] < \infty$ (so $0 < \mathbb{E}[X_{i}^{2}] < \infty$ and $\kappa := \mathbb{E}[X^{4}]/(\mathbb{E}[X^{2}])^{2} < \infty$), and $\sigma_{i}^{2} = X_{i}^{2}$ (note Cauchy–Schwarz $(\mathbb{E}[X^{2}])^{2} \le \mathbb{E}[X^{4}]$ implies ${\kappa \ge 1}$, with $\kappa = 1$ achieved by symmetric Rademacher $X \in \{\pm 1\}$ and $\kappa > 1$ whenever $X^{2}$ is nondegenerate). Beyond the finite-sample denominator approximation noted in the addendum, on $\{\sum_{i=1}^{n}X_{i}^{2} > 0\}$ the exact ratio is $\frac{\boldsymbol{V}_{\widehat{\beta}}}{\mathbb{E}[\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{0} \mid \boldsymbol{X}]} = \frac{(n - 1)\sum_{i=1}^{n}X_{i}^{4}}{(\sum_{i=1}^{n}X_{i}^{2})^{2} - \sum_{i=1}^{n}X_{i}^{4}} = \frac{(1 - n^{-1})(n^{-1}\sum_{i=1}^{n}X_{i}^{4})}{(n^{-1}\sum_{i=1}^{n}X_{i}^{2})^{2} - n^{-2}\sum_{i=1}^{n}X_{i}^{4}} \xrightarrow{p} \frac{\mathbb{E}[X^{4}]}{(\mathbb{E}[X^{2}])^{2}} = \kappa$ as $n \to \infty$ by `Theorem 6.1` (WLLN) and `Theorem 6.6` (CMT), and for $X \sim \mathrm{N}(0, \sigma^{2})$, item 3 of `Theorem 5.1` gives $\mathbb{E}[X^{4}] = 3\sigma^{4}$ so $\kappa = 3$.

**Note.** Section 4.13 Covariance Matrix Estimation Under Homoskedasticity. Source passage: Ch_04/Ch_04.md, lines 815-821; manuscript p. 113.

---

### Example (4.15 log wage standard errors)

**Depends on:** Definition 4.2, Definition (4.13 homoskedastic covariance matrix estimator), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Result (4.15 coefficient standard errors), Example (Section 3.7 Illustration)

**Statement.**
To illustrate, we return to the log wage regression (3.12) of Section 3.7. We calculate that $s^{2}=0.160$. Therefore the homoskedastic covariance matrix estimate is

$$
    \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{0}=\left(\begin{array}{cc}
    5010 & 314 \cr
    314 & 20
    \end{array}\right)^{-1} 0.160=\left(\begin{array}{cc}
    0.002 & -0.031 \cr
    -0.031 & 0.499
    \end{array}\right) .
$$

We also calculate that

$$
    \sum_{i=1}^{n}\left(1-h_{i i}\right)^{-1} X_{i} X_{i}^{\prime} \widehat{e}_{i}^{2}=\left(\begin{array}{ll}
    763.26 & 48.513 \cr
    48.513 & 3.1078
    \end{array}\right) .
$$

Therefore the HC2 covariance matrix estimate is

$$
    \begin{aligned}
    \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC} 2} & =\left(\begin{array}{cc}
    5010 & 314 \cr
    314 & 20
    \end{array}\right)^{-1}\left(\begin{array}{ll}
    763.26 & 48.513 \cr
    48.513 & 3.1078
    \end{array}\right)\left(\begin{array}{cc}
    5010 & 314 \cr
    314 & 20
    \end{array}\right)^{-1} \cr
    & =\left(\begin{array}{cc}
    0.001 & -0.015 \cr
    -0.015 & 0.243
    \end{array}\right) . \tag{4.43}
    \end{aligned}
$$

The standard errors are the square roots of the diagonal elements of these matrices. A conventional format to write the estimated equation with standard errors is

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.031)}{0.155} \mathit{education}+\underset{(0.493)}{0.698} . \tag{4.44}
$$

Alternatively, standard errors could be calculated using the other formulae. We report the different standard errors in the following table.

Table 4.1: Standard Errors

| &nbsp; | Education | Intercept |
| :--- | :--- | :--- |
| Homoskedastic (4.35) | 0.045 | 0.707 |
| HC0 (4.36) | 0.029 | 0.461 |
| HC1 (4.37) | 0.030 | 0.486 |
| HC2 (4.38) | 0.031 | 0.493 |
| HC3 (4.39) | 0.033 | 0.527 |

The homoskedastic standard errors are noticeably different (larger in this case) than the others. The robust standard errors are reasonably close to one another though the HC3 standard errors are larger than the others.

**Referenced equations:**

$$
    \widehat{\log (\textit{wage})}=0.155 \textit{education}+0.698 . \tag{3.12}
$$

$$
    \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{0}=\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} s^{2} . \tag{4.35}
$$

$$
    \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC} 0}=\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\sum_{i=1}^{n} X_{i} X_{i}^{\prime} \widehat{e}_{i}^{2}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} . \tag{4.36}
$$

$$
    \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC} 1}=\left(\frac{n}{n-k}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\sum_{i=1}^{n} X_{i} X_{i}^{\prime} \widehat{e}_{i}^{2}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} . \tag{4.37}
$$

$$
    \begin{aligned}
    \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC} 2} & =\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\sum_{i=1}^{n} X_{i} X_{i}^{\prime} \bar{e}_{i}^{2}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \cr
    & =\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\sum_{i=1}^{n}\left(1-h_{i i}\right)^{-1} X_{i} X_{i}^{\prime} \widehat{e}_{i}^{2}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \tag{4.38}
    \end{aligned}
$$

$$
    \begin{aligned}
    \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC} 3} & =\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\sum_{i=1}^{n} X_{i} X_{i}^{\prime} \widetilde{e}_{i}^{2}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \cr
    & =\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\sum_{i=1}^{n}\left(1-h_{i i}\right)^{-2} X_{i} X_{i}^{\prime} \widehat{e}_{i}^{2}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} . \tag{4.39}
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Checking the exact ${2 \times 2}$ matrix arithmetic for the $n = 20, k = 2$ subsample of Section 3.7: $\det(\boldsymbol{X}'\boldsymbol{X}) = 5010(20) - 314^{2} = 100{,}200 - 98{,}596 = 1604 > 0$, so $(\boldsymbol{X}'\boldsymbol{X})^{-1} = \frac{1}{1604}\bigl[\begin{smallmatrix} 20 & -314 \cr -314 & 5010 \end{smallmatrix}\bigr]$. Multiplying by $s^{2} = 0.160$ yields exact entries $\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{0} = \bigl[\begin{smallmatrix} 0.001995 & -0.031322 \cr -0.031322 & 0.499751 \end{smallmatrix}\bigr]$ (note ${0.499751}$ is truncated rather than rounded to ${0.499}$ in the display, while its square root $\sqrt{0.499751} = 0.70693 \approx 0.707$ and $\sqrt{0.001995} = 0.04467 \approx 0.045$ match Table 4.1). Similarly, sandwiching $\bigl[\begin{smallmatrix} 763.26 & 48.513 \cr 48.513 & 3.1078 \end{smallmatrix}\bigr]$ by $(\boldsymbol{X}'\boldsymbol{X})^{-1}$ gives $\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC2}} = \frac{1}{1604^{2}}\bigl[\begin{smallmatrix} 2397.3688 & -38086.944 \cr -38086.944 & 624992.1 \end{smallmatrix}\bigr] = \bigl[\begin{smallmatrix} 0.0009318 & -0.014804 \cr -0.014804 & 0.242921 \end{smallmatrix}\bigr]$, with square roots $\sqrt{0.0009318} = 0.03053 \approx 0.031$ and $\sqrt{0.242921} = 0.49287 \approx 0.493$ matching (4.44) and Table 4.1, and $\mathrm{HC1} = \sqrt{20/18}\,\mathrm{HC0} = 1.05409\,\mathrm{HC0}$ matching $(0.029, 0.461) \mapsto (0.030, 0.486)$.

**Note.** Section 4.15 Standard Errors. Source passage: Ch_04/Ch_04.md, lines 989-1049; manuscript p. 117.

---

### Example (4.16 singleton dummy variable)

**Depends on:** Definition (4.16 sparse dummy variables), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Definition (4.11 bias-corrected error variance estimator), Assumption 4.3, Result (4.14 unbiasedness of HC2), Result (4.14 conservativeness of HC3)

**Statement.**
To simplify our analysis, we take the extreme case $n_{1}=1$. The ideas extend to the case of $n_{1}>1$ but small, though with less dramatic effects.

In the regression model (4.45) we can calculate that the true covariance matrix of the least squares estimator for the coefficients under the simplifying assumption of conditional homoskedasticity is

$$
    \boldsymbol{V}_{\widehat{\beta}}=\sigma^{2}\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}=\sigma^{2}\left(\begin{array}{cc}
    1 & 1 \cr
    1 & n
    \end{array}\right)^{-1}=\frac{\sigma^{2}}{n-1}\left(\begin{array}{cc}
    n & -1 \cr
    -1 & 1
    \end{array}\right) .
$$

In particular, the variance of the estimator for the coefficient on the dummy variable is

$$
    V_{\widehat{\beta}_{1}}=\sigma^{2} \frac{n}{n-1} .
$$

Essentially, the coefficient $\beta_{1}$ is estimated from a single observation so its variance is roughly unaffected by sample size. An important message is that certain coefficient estimators in the presence of sparse dummy variables will be imprecise, regardless of the sample size. A large sample alone is not sufficient to ensure precise estimation.

Now let's examine the standard HC1 covariance matrix estimator (4.37). The regression has perfect fit for the observation for which $D_{i}=1$ so the corresponding residual is $\widehat{e}_{i}=0$. It follows that $D_{i} \widehat{e}_{i}=0$ for all $i$ (either $D_{i}=0$ or $\widehat{e}_{i}=0$ ). Hence

$$
    \sum_{i=1}^{n} X_{i} X_{i}^{\prime} \widehat{e}_{i}^{2}=\left(\begin{array}{cc}
    0 & 0 \cr
    0 & \sum_{i=1}^{n} \widehat{e}_{i}^{2}
    \end{array}\right)=\left(\begin{array}{cc}
    0 & 0 \cr
    0 & (n-2) s^{2}
    \end{array}\right)
$$

where $s^{2}=(n-2)^{-1} \sum_{i=1}^{n} \widehat{e}_{i}^{2}$ is the bias-corrected estimator of $\sigma^{2}$. Together we find that

$$
    \begin{aligned}
    \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC} 1} & =\left(\frac{n}{n-2}\right) \frac{1}{(n-1)^{2}}\left(\begin{array}{cc}
    n & -1 \cr
    -1 & 1
    \end{array}\right)\left(\begin{array}{cc}
    0 & 0 \cr
    0 & (n-2) s^{2}
    \end{array}\right)\left(\begin{array}{cc}
    n & -1 \cr
    -1 & 1
    \end{array}\right) \cr
    & =s^{2} \frac{n}{(n-1)^{2}}\left(\begin{array}{cc}
    1 & -1 \cr
    -1 & 1
    \end{array}\right) .
    \end{aligned}
$$

In particular, the estimator for $V_{\widehat{\beta}_{1}}$ is

$$
    \widehat{V}_{\widehat{\beta}_{1}}^{\mathrm{HC} 1}=s^{2} \frac{n}{(n-1)^{2}} .
$$

It has expectation

$$
    \mathbb{E}\left[\widehat{V}_{\widehat{\beta}_{1}}^{\mathrm{HC} 1}\right]=\sigma^{2} \frac{n}{(n-1)^{2}}=\frac{V_{\widehat{\beta}_{1}}}{n-1} < < V_{\widehat{\beta}_{1}} .
$$

The variance estimator $\widehat{V}_{\widehat{\beta}_{1}}^{\mathrm{HC} 1}$ is extremely biased for $V_{\widehat{\beta}_{1}}$. It is too small by a multiple of $n$! The reported variance – and standard error – is misleadingly small. The variance estimate erroneously mis-states the precision of $\widehat{\beta}_{1}$.

The fact that $\widehat{V}_{\widehat{\beta}_{1}}^{\mathrm{HC} 1}$ is biased is unlikely to be noticed by an applied researcher. Nothing in the reported output will alert a researcher to the problem.

Another way to see the issue is to consider the estimator $\widehat{\theta}=\widehat{\beta}_{1}+\widehat{\beta}_{2}$ for the sum of the coefficients $\theta=\beta_{1}+\beta_{2}$. This estimator has true variance $\sigma^{2}$. The variance estimator, however is $\widehat{\boldsymbol{V}}_{\widehat{\theta}}^{\mathrm{HC} 1}=0$ ! (It equals the sum of the four elements in $\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC} 1}$ ). Clearly, the estimator "0" is biased for the true value $\sigma^{2}$.

Another insight is to examine the leverage values. The (single) observation with $D_{i}=1$ has

$$
    h_{i i}=\frac{1}{n-1}\left(\begin{array}{ll}
    1 & 1
    \end{array}\right)\left(\begin{array}{cc}
    n & -1 \cr
    -1 & 1
    \end{array}\right)\binom{1}{1}=1 .
$$

This is an extreme leverage value.

A possible solution is to replace the biased covariance matrix estimator $\widehat{V}_{\widehat{\beta}_{1}}^{\mathrm{HC} 1}$ with the unbiased estimator $\widehat{V}_{\widehat{\beta}_{1}}^{\mathrm{HC} 2}$ (unbiased under homoskedasticity) or the conservative estimator $\widehat{V}_{\widehat{\beta}_{1}}^{\mathrm{HC} 3}$. Neither approach can be done in the extreme sparse case $n_{1}=1$ (for $\widehat{V}_{\widehat{\beta}_{1}}^{\mathrm{HC} 2}$ and $\widehat{V}_{\widehat{\beta}_{1}}^{\mathrm{HC} 3}$ cannot be calculated if $h_{i i}=1$ for any observation) but applies otherwise. When $h_{i i}=1$ for an observation then $\widehat{V}_{\widehat{\beta}_{1}}^{\mathrm{HC} 2}$ and $\widehat{V}_{\widehat{\beta}_{1}}^{\mathrm{HC} 3}$ cannot be calculated. In this case unbiased covariance matrix estimation appears to be impossible.

It is unclear if there is a best practice to avoid this situation. Once possibility is to calculate the maximum leverage value. If it is very large calculate the standard errors using several methods to see if variation occurs.

**Referenced equations:**

$$
    Y=\beta_{1} D+\beta_{2}+e . \tag{4.45}
$$

$$
    \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC} 1}=\left(\frac{n}{n-k}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\sum_{i=1}^{n} X_{i} X_{i}^{\prime} \widehat{e}_{i}^{2}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} . \tag{4.37}
$$

**Note (addendum).** Mathematical completion: Assume $n \ge 3$ (so $s^{2} = (n - 2)^{-1}\sum_{i=1}^{n}\widehat{e}_{i}^{2}$ is well-defined; at $n = 2$, $n - k = 0$) and order observations so $D_{1} = 1$ and $D_{2} = \dots = D_{n} = 0$. Then $\widehat{\beta}_{2} = \bar{Y}_{0} := (n - 1)^{-1}\sum_{i=2}^{n}Y_{i}$ and $\widehat{\beta}_{1} = Y_{1} - \bar{Y}_{0}$, giving $\widehat{e}_{1} = Y_{1} - (\widehat{\beta}_{1} + \widehat{\beta}_{2}) = 0$ identically and $\widehat{\theta} = \widehat{\beta}_{1} + \widehat{\beta}_{2} = (1, 1)\widehat{\beta} = Y_{1}$ with true conditional variance $\operatorname{var}[Y_{1} \mid \boldsymbol{X}] = \sigma_{1}^{2}$ ($= \sigma^{2}$ under homoskedasticity), whereas $\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC1}}$ has rank ${1} < 2$ with null vector $(1, 1)'$ so $\widehat{V}_{\widehat{\theta}}^{\mathrm{HC1}} = (1, 1)\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC1}}(1, 1)' = 0$ identically! More generally, for $2 \le n_{1} \le n - 2$ under arbitrary group heteroskedasticity ($\sigma_{1}^{2}, \sigma_{0}^{2}$), $1 - h_{ii} = \frac{n_{1}-1}{n_{1}}$ on $D_{i} = 1$ and $\frac{n_{2}-1}{n_{2}}$ on $D_{i} = 0$ make $\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC2}}$ **exactly conditionally unbiased** ($\mathbb{E}[\widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC2}} \mid \boldsymbol{X}] = \boldsymbol{V}_{\widehat{\beta}}$ even when $\sigma_{1}^{2} \ne \sigma_{0}^{2}$, because $\boldsymbol{P}$ is block-diagonal across the two groups!), whereas at $n_{1} = 1$ ($h_{11} = 1$) no unbiased estimator of $\sigma_{1}^{2}$ (hence of $V_{\widehat{\beta}_{1}} = \sigma_{1}^{2} + \frac{\sigma_{0}^{2}}{n-1}$) exists over unrestricted heteroskedastic laws because a single observation $Y_{1}$ cannot separate $\beta_{1} + \beta_{2}$ from $\sigma_{1}^{2}$ (`hansen_2022_probabilitystatistics :: Definition (6.13 bias-corrected variance estimator)`).

**Note.** Section 4.16 Estimation with Sparse Dummy Variables. Source passage: Ch_04/Ch_04.md, lines 1063-1151; manuscript p. 118-119.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (Section 4.17 Computation)

**Depends on:** Definition 4.2, Definition (4.13 homoskedastic covariance matrix estimator), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Example (Section 3.25 Programming)

**Statement.**
We illustrate methods to compute standard errors for equation (3.13) extending the code of Section 3.25.

**Stata do File (continued)**

```stata
*       Homoskedastic formula (4.35):
reg wage education experience exp2 if (mnwf == 1)
*       HC1 formula (4.37):
reg wage education experience exp2 if (mnwf == 1), r
*       HC2 formula (4.38):
reg wage education experience exp2 if (mnwf == 1), vce(hc2)
*       HC3 formula (4.39):
reg wage education experience exp2 if (mnwf == 1), vce(hc3)
```

**R Program File (continued)**

```r
n <- nrow(y)
k <- ncol(x)
a <- n/(n-k)
sig2 <- (t(e) %*% e)/(n-k)
u1 <- x*(e%*%matrix(1,1,k))
u2 <- x*((e/sqrt(1-leverage))%*%matrix(1,1,k))
u3 <- x*((e/(1-leverage))%*%matrix(1,1,k))
xx <- solve(t(x)%*%x)
v0 <- xx*sig2
v1 <- xx %*% (t(u1)%*%u1) %*% xx
v1a <- a * xx %*% (t(u1)%*%u1) %*% xx
v2 <- xx %*% (t(u2)%*%u2) %*% xx
v3 <- xx %*% (t(u3)%*%u3) %*% xx
s0 <- sqrt(diag(v0))         # Homoskedastic formula
s1 <- sqrt(diag(v1))         # HC0
s1a <- sqrt(diag(v1a))       # HC1
s2 <- sqrt(diag(v2))         # HC2
s3 <- sqrt(diag(v3))         # HC3
```

**MATLAB Program File (continued)**

```matlab
[n,k]=size(x);
a=n/(n-k);
sig2=(e’*e)/(n-k);
u1=x.*e;u2=x.*(e./sqrt(1-leverage));
u3=x.*(e./(1-leverage));
xx=inv(x’*x);
v0=xx*sig2;
v1=xx*(u1’*u1)*xx;
v1a=a*xx*(u1’*u1)*xx;
v2=xx*(u2’*u2)*xx;
v3=xx*(u3’*u3)*xx;
s0=sqrt(diag(v0));           # Homoskedastic formula
s1=sqrt(diag(v1));           # HC0 formula
s1a=sqrt(diag(v1a));         # HC1 formula
s2=sqrt(diag(v2));           # HC2 formula
s3=sqrt(diag(v3));           # HC3 formula
```

**Referenced equations:**

$$
    \widehat{\log (\textit{wage})}=0.143 \textit{education}+0.036 \textit{experience}-0.071 \textit{experience}^{2} / 100+0.575 \text {. } \tag{3.13}
$$

$$
    \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{0}=\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} s^{2} . \tag{4.35}
$$

$$
    \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC} 1}=\left(\frac{n}{n-k}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\sum_{i=1}^{n} X_{i} X_{i}^{\prime} \widehat{e}_{i}^{2}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} . \tag{4.37}
$$

$$
    \begin{aligned}
    \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC} 2} & =\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\sum_{i=1}^{n} X_{i} X_{i}^{\prime} \bar{e}_{i}^{2}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \cr
    & =\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\sum_{i=1}^{n}\left(1-h_{i i}\right)^{-1} X_{i} X_{i}^{\prime} \widehat{e}_{i}^{2}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \tag{4.38}
    \end{aligned}
$$

$$
    \begin{aligned}
    \widehat{\boldsymbol{V}}_{\widehat{\beta}}^{\mathrm{HC} 3} & =\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\sum_{i=1}^{n} X_{i} X_{i}^{\prime} \widetilde{e}_{i}^{2}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \cr
    & =\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1}\left(\sum_{i=1}^{n}\left(1-h_{i i}\right)^{-2} X_{i} X_{i}^{\prime} \widehat{e}_{i}^{2}\right)\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} . \tag{4.39}
    \end{aligned}
$$

**Note (printed slip).** In the MATLAB listing the five end-of-line comments (Homoskedastic formula, HC0 formula, HC1 formula, HC2 formula, HC3 formula) are introduced by #, as printed. MATLAB's comment character is %, as in the MATLAB listing of Section 4.21; # is not a comment marker in MATLAB, so those five lines do not run in MATLAB as printed.

**Note (printed slip).** In the Stata listing each of the four regressions carries the qualifier if (mnwf == 1). The Section 3.25 do-file that this listing continues creates no variable named mnwf; the subsample indicator it creates for the regression of equation (3.13) is sam. As printed the four commands stop because mnwf does not exist; read sam for mnwf.

**Note (printed slip).** In the R listing sig2 <- (t(e) %*% e)/(n-k) is a 1 × 1 matrix, so the line v0 <- xx*sig2 stops with the error “non-conformable arrays” and s0 cannot then be computed. The line runs as v0 <- xx*as.numeric(sig2); the other lines of the listing run as printed.

**Note (printed slip).** In the MATLAB listing the transpose operator is printed as a typographic apostrophe (’) and is transcribed as printed. MATLAB requires the plain apostrophe ('), so the lines containing it must be retyped before they will run.

**Note.** The three listings continue the wage-equation programs in Section 3.25. Section 4.17 Computation. Source passage: Ch_04/Ch_04.md, lines 1155-1212; manuscript p. 119-120.

---

### Example (Section 4.19 Empirical Example)

**Depends on:** Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Definition 4.2

**Statement.**
We again return to our wage equation but use a much larger sample of all individuals with at least 12 years of education. For regressors we include years of education, potential work experience, experience squared, and dummy variable indicators for the following: female, female union member, male union member, married female${ }^{1}$, married male, formerly married female${ }^{2}$, formerly married male, Hispanic, Black, American Indian, Asian, and mixed race${ }^{3}$. The available sample is 46,943 so the parameter estimates are quite precise and reported in Table 4.2. For standard errors we use the unbiased HC2 formula.

Table 4.2 displays the parameter estimates in a standard tabular format. Parameter estimates and standard errors are reported for all coefficients. In addition to the coefficient estimates the table also reports the estimated error standard deviation and the sample size. These are useful summary measures of fit which aid readers.

Table 4.2: OLS Estimates of Linear Equation for log(wage)

| &nbsp; | $\widehat{\beta}$ | $s(\widehat{\beta})$ |
| :--- | :--- | :--- |
| Education | 0.117 | 0.001 |
| Experience | 0.033 | 0.001 |
| Experience${ }^{2}$/100 | -0.056 | 0.002 |
| Female | -0.098 | 0.011 |
| Female Union Member | 0.023 | 0.020 |
| Male Union Member | 0.095 | 0.020 |
| Married Female | 0.016 | 0.010 |
| Married Male | 0.211 | 0.010 |
| Formerly Married Female | -0.006 | 0.012 |
| Formerly Married Male | 0.083 | 0.015 |
| Hispanic | -0.108 | 0.008 |
| Black | -0.096 | 0.008 |
| American Indian | -0.137 | 0.027 |
| Asian | -0.038 | 0.013 |
| Mixed Race | -0.041 | 0.021 |
| Intercept | 0.909 | 0.021 |
| $\widehat{\sigma}$ | 0.565 | &nbsp; |
| Sample Size | 46,943 | &nbsp; |


Standard errors are heteroskedasticity-consistent (Horn-Horn-Duncan formula).

As a general rule it is advisable to always report standard errors along with parameter estimates. This allows readers to assess the precision of the parameter estimates, and as we will discuss in later chapters, form confidence intervals and t-tests for individual coefficients if desired.

The results in Table 4.2 confirm our earlier findings that the return to a year of education is approximately 12\%, the return to experience is concave, single women earn approximately 10\% less then single men, and Blacks earn about 10\% less than whites. In addition, we see that Hispanics earn about 11\% less than whites, American Indians 14\% less, and Asians and Mixed races about 4\% less. We also see there are wage premiums for men who are members of a labor union (about 10\%), married (about 21\%) or formerly married (about 8\%), but no similar premiums are apparent for women.

${ }^{1}$ Defining "married" as marital code 1, 2, or 3.

${ }^{2}$ Defining "formerly married" as marital code 4, 5, or 6.

${ }^{3}$ Race code 6 or higher.

**Note (addendum).** Mathematical completion: With $n = 46{,}943$ and $k = 16$, $(n/(n - k))^{1/2} = (46943/46927)^{1/2} = 1.00017$, so $\widehat{\sigma} = 0.565$ and $s$ agree to three decimal places. Note from `Result (2.4 geometric mean comparison)` that multiplying log-wage dummy coefficients $\widehat{\beta}_{j}$ by ${100}$ gives the first-order logarithmic approximation $100\widehat{\beta}_{j}$ to the exact conditional geometric-mean percentage difference $100(\exp(\widehat{\beta}_{j}) - 1)$: while close for small $\vert\widehat{\beta}_{j}\vert$ (e.g. Black $-0.096 \mapsto 100(e^{-0.096} - 1) = -9.15\%$), for Married Male $\widehat{\beta}_{j} = 0.211$ the exact geometric-mean premium is $100(e^{0.211} - 1) = 23.49\%$ (versus the $21\%$ log-point approximation).

**Note.** Section 4.19 Empirical Example. Source passage: Ch_04/Ch_04.md, lines 1257-1289, 1940-1944; manuscript p. 122-123.

---

### Example (4.20 two correlated regressors)

**Depends on:** Definition (4.20 near multicollinearity), Theorem 4.2

**Statement.**
We can see the impact of near multicollinearity on precision in a simple homoskedastic linear regression model with two regressors

$$
    Y=X_{1} \beta_{1}+X_{2} \beta_{2}+e,
$$

and

$$
    \frac{1}{n} \boldsymbol{X}^{\prime} \boldsymbol{X}=\left(\begin{array}{cc}
    1 & \rho \cr
    \rho & 1
    \end{array}\right) .
$$

In this case

$$
    \operatorname{var}[\widehat{\beta} \mid \boldsymbol{X}]=\frac{\sigma^{2}}{n}\left(\begin{array}{cc}
    1 & \rho \cr
    \rho & 1
    \end{array}\right)^{-1}=\frac{\sigma^{2}}{n\left(1-\rho^{2}\right)}\left(\begin{array}{cc}
    1 & -\rho \cr
    -\rho & 1
    \end{array}\right) .
$$

The correlation $\rho$ indexes collinearity since as $\rho$ approaches 1 the matrix becomes singular. We can see the effect of collinearity on precision by observing that the variance of a coefficient estimate $\sigma^{2}\left[n\left(1-\rho^{2}\right)\right]^{-1}$ approaches infinity as $\rho$ approaches 1. Thus the more "collinear" are the regressors the worse the precision of the individual coefficient estimates.

What is happening is that when the regressors are highly dependent it is statistically difficult to disentangle the impact of $\beta_{1}$ from that of $\beta_{2}$. As a consequence the precision of individual estimates are reduced.

**Note (addendum).** Mathematical completion: For $\frac{1}{n}\boldsymbol{X}'\boldsymbol{X} = \bigl[\begin{smallmatrix} 1 & \rho \cr \rho & 1 \end{smallmatrix}\bigr]$, the eigenvalues are $1 + \rho$ and $1 - \rho$ with determinant $1 - \rho^{2}$, so positive definiteness $\boldsymbol{X}'\boldsymbol{X} > \mathbf{0}$ holds **if and only if** $\rho \in (-1, 1)$ (both $\rho \to +1$ *and* $\rho \to -1$ cause strict multicollinearity and send $\operatorname{var}[\widehat{\beta}_{j} \mid \boldsymbol{X}] = \frac{\sigma^{2}}{n(1 - \rho^{2})} \to +\infty$, where $\mathrm{VIF}_{1} = \mathrm{VIF}_{2} = (1 - \rho^{2})^{-1}$). Notice also that although individual slope variances explode as ${\rho \to 1}$, $\operatorname{cov}(\widehat{\beta}_{1}, \widehat{\beta}_{2} \mid \boldsymbol{X}) = -\frac{\rho\sigma^{2}}{n(1 - \rho^{2})}$ becomes strongly negative so the sum $\widehat{\beta}_{1} + \widehat{\beta}_{2}$ remains precisely estimated with $\operatorname{var}[\widehat{\beta}_{1} + \widehat{\beta}_{2} \mid \boldsymbol{X}] = \frac{2\sigma^{2}(1 - \rho)}{n(1 - \rho^{2})} = \frac{2\sigma^{2}}{n(1 + \rho)} \to \frac{\sigma^{2}}{n} < \infty$ as ${\rho \uparrow 1}$.

**Note.** Section 4.20 Multicollinearity. Source passage: Ch_04/Ch_04.md, lines 1297-1326; manuscript p. 123.

---

### Example (4.21 Kenyan school tracking)

**Depends on:** none

**Statement.**
It might be easiest to understand the idea of clusters by considering a concrete example. Duflo, Dupas, and Kremer (2011) investigate the impact of tracking (assigning students based on initial test score) on educational attainment in a randomized experiment. An extract of their data set is available on the textbook webpage in the file `DDK2011`.

In 2005, 140 primary schools in Kenya received funding to hire an extra first grade teacher to reduce class sizes. In half of the schools (selected randomly) students were assigned to classrooms based on an initial test score ("tracking"); in the remaining schools the students were randomly assigned to classrooms. For their analysis the authors restricted attention to the 121 schools which initially had a single first-grade class.

The key regression${ }^{4}$ in the paper is

$$
    \mathit{TestScore}_{i g}=-0.071+0.138 \mathit{Tracking}_{g}+e_{i g} \tag{4.46}
$$

where $\mathit{TestScore}_{i g}$ is the standardized test score (normalized to have mean 0 and variance 1) of student $i$ in school $g$, and $\mathit{Tracking}_{g}$ is a dummy equal to 1 if school $g$ was tracking. The OLS estimates indicate that schools which tracked the students had an overall increase in test scores by about 0.14 standard deviations, which is meaningful. More general versions of this regression are estimated, many of which take the form

$$
    \mathit{TestScore}_{i g}=\alpha+\gamma \mathit{Tracking}_{g}+X_{i g}^{\prime} \beta+e_{i g} \tag{4.47}
$$

where $X_{i g}$ is a set of controls specific to the student (including age, gender, and initial test score).

${ }^{4}$ Table 2, column (1). Duflo, Dupas and Kremer (2011) report a coefficient estimate of 0.139, perhaps due to a slightly different calculation to standardize the test score.

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1348-1364, 1946-1946; manuscript p. 124.

**Note (references).** (1) Duflo, Esther, Pascaline Dupas, and Michael Kremer (2011): “Peer effects, teacher incentives, and the impact of tracking: Evidence from a randomized evaluation in Kenya,” *American Economic Review*, 101, 1739-1774. · [DOI 10.1257/aer.101.5.1739](https://doi.org/10.1257/aer.101.5.1739)

---

### Example (4.21 tracking with individual controls)

**Depends on:** Example (4.21 Kenyan school tracking), Definition (4.21 clustered regression model)

**Statement.**
In the regression (4.46) the conditional expectation is necessarily linear and satisfies (4.50) since the regressor $\mathit{Tracking}_{g}$ is a dummy variable at the cluster level. In the regression (4.47) with individual controls, (4.50) requires that the achievement of any student is unaffected by the individual controls (e.g. age, gender, and initial test score) of other students within the same school.

**Referenced equations:**

$$
    \mathit{TestScore}_{i g}=-0.071+0.138 \mathit{Tracking}_{g}+e_{i g} \tag{4.46}
$$

$$
    \mathit{TestScore}_{i g}=\alpha+\gamma \mathit{Tracking}_{g}+X_{i g}^{\prime} \beta+e_{i g} \tag{4.47}
$$

$$
    \mathbb{E}\left[\boldsymbol{e}_{g} \mid \boldsymbol{X}_{g}\right]=0 . \tag{4.50}
$$

**Note (addendum).** Mathematical completion: Formally, in (4.46) the $n_{g} \times 2$ cluster design matrix is $\boldsymbol{X}_{g} = \mathbf{1}_{n_{g}}(\mathit{Tracking}_{g}, 1)$, so $\sigma(\boldsymbol{X}_{g}) = \sigma(\mathit{Tracking}_{g})$ is generated by a single binary indicator $\mathit{Tracking}_{g} \in \{0, 1\}$. Assuming $\mathbb{E}\vert Y_{ig}\vert < \infty$ and common conditional means $\mu_{d} := \mathbb{E}[Y_{ig} \mid \mathit{Tracking}_{g} = d]$ across students $i = 1, \dots, n_{g}$ for $d \in \{0, 1\}$ (guaranteed by random school assignment of tracking!), every function on $\{0, 1\}$ is affine: $\mathbb{E}[Y_{ig} \mid \boldsymbol{X}_{g}] = \mathbb{E}[Y_{ig} \mid \mathit{Tracking}_{g}] = \mu_{0} + (\mu_{1} - \mu_{0})\mathit{Tracking}_{g}$ (`Theorem 2.5`), proving (4.50) without parametric functional-form assumptions; by contrast, in (4.47) $\sigma(\boldsymbol{X}_{g}) = \sigma(\mathit{Tracking}_{g}, X_{1g}, \dots, X_{n_{g}g})$ requires both functional-form linearity and zero within-school peer/contextual spillovers from $\{X_{\ell g}\}_{\ell \ne i}$ onto $Y_{i g}$.

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1420-1420; manuscript p. 126.

---

### Example (4.21 school variance inflation)

**Depends on:** Example (4.21 Kenyan school tracking), Result (4.21 Moulton variance formula)

**Statement.**
In the Kenyan school example the average cluster size is 48. If $\rho=0.25$ this means the exact variance exceeds the conventional formula by a factor of about twelve. In this case the correct standard errors (the square root of the variance) are a multiple of about three times the conventional formula. This is a substantial difference and should not be neglected.

**Note (addendum).** Mathematical completion: With $n = 5795$ and $G = 121$ ($\bar{n} = n/G = 47.89 \approx 48$) and $\rho = 0.25$, the equal-sized Moulton factor (4.53) is ${1} + 0.25(48 - 1) = 12.75$, giving standard-error multiplier $\sqrt{12.75} = 3.571$. Furthermore, when cluster sizes $n_{g}$ vary across clusters (here $19 \le n_{g} \le 62$) for a cluster-invariant binary treatment $D_{g}$ with balanced treatment share across sizes, direct evaluation of (4.51)–(4.52) replaces $\bar{n}$ in (4.53) by $\tilde{n} \approx \frac{\sum_{g=1}^{G} n_{g}^{2}}{n} \ge \bar{n}$ (by Cauchy–Schwarz $\sum_{g=1}^{G} n_{g}^{2} \ge G\bar{n}^{2} = n\bar{n}$), so cluster-size heterogeneity **increases** the Moulton variance inflation factor even above $1 + \rho(\bar{n} - 1)$!

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1468-1468; manuscript p. 127.

---

### Example (4.21 clustered school standard errors)

**Depends on:** Example (4.21 Kenyan school tracking), Definition (4.21 cluster-robust covariance estimator), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Definition 4.2

**Statement.**
To illustrate in the context of the Kenyan schooling example we present the regression of student test scores on the school-level tracking dummy with two standard errors displayed. The first (in parenthesis) is the conventional robust standard error. The second [in square brackets] is the clustered standard error (4.55)-(4.56) where clustering is at the level of the school.

$$
    \begin{array}{rcccl}\mathit{TestScore}_{i g}=- & 0.071 & + & 0.138 & \mathit{Tracking}_{g}+e_{i g}. \cr & (0.019) & & (0.026) & \cr & [0.054] & & [0.078] & \end{array} \tag{4.60}
$$

We can see that the cluster-robust standard errors are roughly three times the conventional robust standard errors. Consequently, confidence intervals for the coefficients are greatly affected by the choice.

**Referenced equations:**

$$
    \widehat{\boldsymbol{V}}_{\widehat{\beta}}=a_{n}\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \widehat{\Omega}_{n}\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \tag{4.55}
$$

$$
    a_{n}=\left(\frac{n-1}{n-k}\right)\left(\frac{G}{G-1}\right) . \tag{4.56}
$$

**Note (addendum).** Mathematical completion: In (4.60), the ratios of school-clustered to conventional heteroskedasticity-robust standard errors are ${0.078}/0.026 = 3.000$ on $\mathit{Tracking}_{g}$ and ${0.054}/0.019 = 2.842$ on the intercept (corresponding to variance inflation ratios of ${9.00}$ and ${8.08}$); inverting the Moulton factor $1 + \rho(\bar{n} - 1) \approx 9.0$ at $\bar{n} \approx 48$ (`Result (4.21 Moulton variance formula)`) implies an intra-school residual correlation of $\widehat{\rho} \approx 8/47 \approx 0.17$.

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1515-1521; manuscript p. 128.

---

### Example (4.21 clustered regression programs)

**Depends on:** Example (4.21 clustered school standard errors), Definition (4.21 cluster-robust covariance estimator)

**Statement.**
For illustration, we list here the commands needed to produce the regression results with clustered standard errors in Stata, R, and MATLAB.

**Stata do File**

```stata
*       Load data:
use "DDK2011.dta"
*       Standard the test score variable to have mean zero and unit variance:
egen testscore = std(totalscore)
*       Regression with standard errors clustered at the school level:
reg testscore tracking, cluster(schoolid)
```

You can see that clustered standard errors are simple to calculate in Stata.

**R Program File**

```r
# Load the data and create variables
data <- read.table("DDK2011.txt",header=TRUE,sep="\ t")
y <- scale(as.matrix(data$totalscore))
n <- nrow(y)
x <- cbind(as.matrix(data$tracking),matrix(1,n,1))
schoolid <- as.matrix(data$schoolid)
k <- ncol(x)
xx <- t(x)%*%x
invx <- solve(xx)
beta <- solve(xx,t(x)%*%y)
xe <- x*rep(y-x%*%beta,times=k)
# Clustered robust standard error
xe_sum <- rowsum(xe,schoolid)
G <- nrow(xe_sum)
omega <- t(xe_sum)%*%xe_sum
scale <- G/(G-1)*(n-1)/(n-k)
V_clustered <- scale*invx%*%omega%*%invx
se_clustered <- sqrt(diag(V_clustered))
print(beta)
print(se_clustered)
```

Programming clustered standard errors in R is also relatively easy due to the convenient `rowsum` command which sums variables within clusters.

**MATLAB Program File**

```matlab
% Load the data and create variables
data = xlsread(’DDK2011.xlsx’);
schoolid = data(:,2);
tracking = data(:,7);
totalscore = data(:,62);
y = (totalscore - mean(totalscore))./std(totalscore);
x = [tracking,ones(size(y,1),1)];
[n,k] = size(x);
xx = x’*x;
invx = inv(xx);
beta = xx\(x’*y)
e = y - x*beta;
% Clustered robust standard error
[schools,~,schoolidx] = unique(schoolid);
G = size(schools,1);
cluster_sums = zeros(G,k);
for j = 1:k
cluster_sums(:,j) = accumarray(schoolidx,x(:,j).*e);
end
omega = cluster_sums’*cluster_sums;
scale = G/(G-1)*(n-1)/(n-k);
V_clustered = scale*invx*omega*invx;
se_clustered = sqrt(diag(V_clustered));
display(beta);
display(se_clustered);
```

Here we see that programming clustered standard errors in MATLAB is less convenient than the other packages but still can be executed with just a few lines of code. This example uses the `accumarray` command which is similar to the `rowsum` command in R but only can be applied to vectors (hence the loop across the regressors) and works best if the *clusterid* variable are indices (which is why the original *schoolid* variable is transformed into indices in *schoolidx*. Application of these commands requires care and attention.

**Note (printed slip).** The R listing prints sep="\ t" with a space between the backslash and the t. The tab separator in R is "\t" with no space; as printed, R reads the string as a space followed by t and read.table stops with an error because the separator must be a single character.

**Note (printed slip).** In the MATLAB listing the transpose operator and the quotation marks around the file name are printed as typographic apostrophes (’) and are transcribed as printed. MATLAB requires the plain apostrophe ('), so those lines must be retyped before they will run.

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1523-1595; manuscript p. 128-130.

---

### Example (4.22 state-level clustering)

**Depends on:** Definition (4.21 cluster-robust covariance estimator), Assumption 4.4, Result (4.22 inference with few heterogeneous clusters)

**Statement.**
Many empirical studies on U.S. data cluster at the "state" level meaning that there are 50 or 51 clusters (the District of Columbia is typically treated as a state). The number of observations vary considerably across states since the populations are highly unequal. Thus when you read empirical papers with individual-level data but clustered at the "state" level you should be cautious and recognize that this is equivalent to inference with a small number of extremely heterogeneous observations.

**Note.** Section 4.22 Inference with Clustered Samples. Source passage: Ch_04/Ch_04.md, lines 1606-1606; manuscript p. 131.

---

### Example (4.22 single treated cluster)

**Depends on:** Example (4.21 Kenyan school tracking), Definition (4.16 sparse dummy variables), Definition (4.21 cluster-robust covariance estimator), Result (4.22 inference with few heterogeneous clusters)

**Statement.**
A further complication occurs when we are interested in treatment as in the tracking example given in the previous section. In many cases (including Duflo, Dupas, and Kremer (2011)) the interest is in the effect of a treatment applied at the cluster level (e.g., schools). In many cases (not, however, Duflo, Dupas, and Kremer (2011)), the number of treated clusters is small relative to the total number of clusters; in an extreme case there is just a single treated cluster. Based on the reasoning given above these applications should be interpreted as equivalent to heteroskedasticity-robust inference with a sparse dummy variable as discussed in Section 4.16. As discussed there, standard error estimates can be erroneously small. In the extreme of a single treated cluster (in the example, if only a single school was tracked) then the estimated coefficient on *tracking* will be very imprecisely estimated yet will have a misleadingly small cluster standard error. In general, reported standard errors will greatly understate the imprecision of parameter estimates.

**Note (addendum).** Mathematical completion: Deriving the exact cluster-level algebra paralleling `Example (4.16 singleton dummy variable)`: in $Y_{ig} = \beta_{1}D_{g} + \beta_{2} + e_{ig}$ where $D_{1} = 1$ and $D_{2} = \dots = D_{G} = 0$ ($G \ge 3$), OLS yields $\widehat{\beta}_{2} = \bar{Y}_{0} := (\sum_{g=2}^{G}n_{g})^{-1}\sum_{g=2}^{G}\sum_{i=1}^{n_{g}}Y_{ig}$ and $\widehat{\beta}_{1} = \bar{Y}_{1} - \bar{Y}_{0}$ ($\bar{Y}_{1} := n_{1}^{-1}\sum_{i=1}^{n_{1}}Y_{i1}$), so cluster ${1}$'s residual sum vanishes identically: $\sum_{i=1}^{n_{1}}\widehat{e}_{i1} = n_{1}(\bar{Y}_{1} - \widehat{\beta}_{1} - \widehat{\beta}_{2}) = 0$! Since $X_{i1} = (1, 1)'$ is constant within cluster ${1}$, cluster ${1}$'s score vector is $\boldsymbol{s}_{1} = \sum_{i=1}^{n_{1}}X_{i1}\widehat{e}_{i1} = (0, 0)'$ identically, so $\widehat{\Omega}_{n} = \sum_{g=2}^{G}(\sum_{i=1}^{n_{g}}\widehat{e}_{ig})^{2}\bigl[\begin{smallmatrix} 0 & 0 \cr 0 & 1 \end{smallmatrix}\bigr]$ has rank ${\le 1}$ and completely omits $\operatorname{var}[\bar{e}_{1}]$. Under equal cluster sizes $n_{g} = N$ and homogeneous $\operatorname{var}[\bar{e}_{g}] = v > 0$, true $V_{\widehat{\beta}_{1}} = \frac{G}{G-1}v$ stays bounded away from ${0}$, whereas $\mathbb{E}[\widehat{V}_{\widehat{\beta}_{1}}] = a_{n}\frac{G - 2}{(G - 1)^{2}}v = O(G^{-1})$ understates true variance by a factor of order $G$, and $\mathrm{CR3}$ is undefined because $\boldsymbol{H}_{11} = N^{-1}\mathbf{1}_{N}\mathbf{1}_{N}'$ has $\lambda_{\max}(\boldsymbol{H}_{11}) = 1$ (MacKinnon and Webb (2017)).

**Note.** Section 4.22 Inference with Clustered Samples. Source passage: Ch_04/Ch_04.md, lines 1608-1608; manuscript p. 131.

**Note (references).** (1) Duflo, Esther, Pascaline Dupas, and Michael Kremer (2011): “Peer effects, teacher incentives, and the impact of tracking: Evidence from a randomized evaluation in Kenya,” *American Economic Review*, 101, 1739-1774. · [DOI 10.1257/aer.101.5.1739](https://doi.org/10.1257/aer.101.5.1739) (2) MacKinnon, James G. and Matthew D. Webb (2017): “Wild bootstrap inference for wildly different cluster sizes,” *Journal of Applied Econometrics*, 32, 233-254. · [DOI 10.1002/jae.2508](https://doi.org/10.1002/jae.2508)

---

### Example (4.23 school versus zone clustering)

**Depends on:** Example (4.21 Kenyan school tracking), Result (4.23 clustering level and covariance estimation), Result (4.22 inference with few heterogeneous clusters)

**Statement.**
To illustrate the thought experiment consider the empirical example of Duflo, Dupas, and Kremer (2011). They reported standard errors clustered at the school level and the application uses 111 schools. Thus $G=111$ is the effective sample size. The number of observations (students) ranges from 19 to 62, which is reasonably homogeneous. This seems like a well balanced application of clustered variance estimation. However, one could imagine clustering at a different level of aggregation. We might consider clustering at a less aggregate level such as the classroom level, but this cannot be done in this particular application as there was only one classroom per school. Clustering at a more aggregate level could be done in this application at the level of the "zone". However, there are only 9 zones. Thus if we cluster by zone, $G=9$ is the effective sample size which would lead to imprecise standard errors. In this particular example clustering at the school level (as done by the authors) is indeed the prudent choice.

**Note (printed slip).** This paragraph says the application uses 111 schools and that G = 111. Section 4.21 gives 121 schools and G = 121 for the same estimation sample, and 121 is the count consistent with its other figures (n = 5795 students and an average cluster size of 48).

**Note (addendum).** Mathematical completion: Beyond high sampling variance (`Result (4.23 clustering level and covariance estimation)`), clustering at the $G = 9$ zone level imposes the deterministic rank ceiling $\operatorname{rank}(\widehat{\boldsymbol{V}}_{\widehat{\beta}}) \le \min(k, G - 1) = \min(k, 8)$ (`Definition (4.21 cluster-robust covariance estimator)`), so any specification with $k \ge 9$ regressors produces a singular zone-clustered covariance matrix incapable of testing $q \ge 9$ joint restrictions.

**Note.** Section 4.23 At What Level to Cluster? Source passage: Ch_04/Ch_04.md, lines 1625-1625; manuscript p. 132.

**Note (references).** (1) Duflo, Esther, Pascaline Dupas, and Michael Kremer (2011): “Peer effects, teacher incentives, and the impact of tracking: Evidence from a randomized evaluation in Kenya,” *American Economic Review*, 101, 1739-1774. · [DOI 10.1257/aer.101.5.1739](https://doi.org/10.1257/aer.101.5.1739)
