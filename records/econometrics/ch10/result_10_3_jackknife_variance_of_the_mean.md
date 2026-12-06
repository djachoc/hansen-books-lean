[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.3 jackknife variance of the mean)

**Depends on:** Definition (10.3 jackknife variance estimator)

**Regime.** Random sample, arithmetic mean and leave-one-out means.

**Delivers.** Equality with the conventional variance estimator for the sample mean.

**Statement.**
The jackknife estimate of variance (10.1) is then

$$
    \begin{aligned}
    \widehat{𝑽} _ {\bar{Y}}^{\text {jack }} & =\frac{n-1}{n} \sum _ {i=1}^{n}\left(\frac{1}{n-1}\right)^{2}\left(\bar{Y}-Y _ {i}\right)\left(\bar{Y}-Y _ {i}\right)^{\prime} \cr
    & =\frac{1}{n}\left(\frac{1}{n-1}\right) \sum _ {i=1}^{n}\left(\bar{Y}-Y _ {i}\right)\left(\bar{Y}-Y _ {i}\right)^{\prime}. \qquad (10.3)
    \end{aligned}
$$

This is identical to the conventional estimator for the variance of $\bar{Y}$. Indeed, Tukey proposed the $(n-1) / n$ scaling in (10.1) so that $\widehat{𝑽} _ {\bar{Y}}^{\text {jack }}$ precisely equals the conventional estimator.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{jack}}=\frac{n-1}{n} \sum _ {i=1}^{n}\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)^{\prime} \qquad (10.1)
$$

**Proof.**
The formula (10.1) is not immediately intuitive so may benefit from some motivation. We start by examining the sample mean $\bar{Y}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}$ for $Y \in ℝ^{m}$. The leave-one-out estimator is

$$
    \bar{Y} _ {(-i)}=\frac{1}{n-1} \sum _ {j \neq i} Y _ {j}=\frac{n}{n-1} \bar{Y}-\frac{1}{n-1} Y _ {i} . \qquad (10.2)
$$

The sample mean of the leave-one-out estimators is

$$
    \frac{1}{n} \sum _ {i=1}^{n} \bar{Y} _ {(-i)}=\frac{n}{n-1} \bar{Y}-\frac{1}{n-1} \bar{Y}=\bar{Y}.
$$

The difference is

$$
    \bar{Y} _ {(-i)}-\bar{Y}=\frac{1}{n-1}\left(\bar{Y}-Y _ {i}\right) .
$$

**Note (addendum).** Mathematical completion (valid proof of `Result (10.3 jackknife variance of the mean)`): For vector-valued observations $Y _ i \in ℝ^q$ with $n \ge 2$, the algebraic identity $\widehat{𝑽} _ {\bar{Y}}^{\mathrm{jack}} = \frac{1}{n(n-1)}\sum _ {i=1}^n (Y _ i - \bar{Y})(Y _ i - \bar{Y})'$ holds deterministically for every sample $(Y _ 1, \dots, Y _ n) \in (ℝ^q)^n$ without distributional assumptions because $\bar{Y} _ {(-i)} - \bar{Y} = \frac{1}{n-1}(n\bar{Y} - Y _ i) - \bar{Y} = -\frac{1}{n-1}(Y _ i - \bar{Y})$ implies $\bar{\theta} = \frac{1}{n}\sum _ {i=1}^n \bar{Y} _ {(-i)} = \bar{Y} - \frac{1}{n(n-1)}\sum _ {i=1}^n (Y _ i - \bar{Y}) = \bar{Y}$ and hence $\frac{n-1}{n}\sum _ {i=1}^n (\bar{Y} _ {(-i)} - \bar{\theta})(\bar{Y} _ {(-i)} - \bar{\theta})' = \frac{n-1}{n}\cdot \frac{1}{(n-1)^2}\sum _ {i=1}^n (Y _ i - \bar{Y})(Y _ i - \bar{Y})' = \frac{1}{n} s _ Y^2$; if in addition $Y _ 1, \dots, Y _ n$ are i.i.d. in $L^2(ℙ)$ with $𝔼[\Vert Y _ i\Vert^2] \lt \infty$ and $\Sigma = \mathop{\mathrm{var}}\nolimits(Y _ i)$, then $𝔼[\widehat{𝑽} _ {\bar{Y}}^{\mathrm{jack}}] = \frac{1}{n}\Sigma = \mathop{\mathrm{var}}\nolimits(\bar{Y})$ exactly in finite samples and $n\widehat{𝑽} _ {\bar{Y}}^{\mathrm{jack}} = s _ Y^2 \xrightarrow{p} \Sigma$ by `Theorem 6.1` (dropping $𝔼[\Vert Y _ i\Vert^2] \lt \infty$, e.g. i.i.d. Cauchy $Y _ i$, leaves the algebraic identity intact while $n\widehat{𝑽} _ {\bar{Y}}^{\mathrm{jack}}$ diverges in probability).

**Note.** The argument is in the running text on working-copy lines 78–94. Section 10.3 Jackknife Estimation of Variance. Source passage: Ch_10/Ch_10.md, lines 96-105; proof lines 78-94; manuscript p. 259.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L291-L363)
