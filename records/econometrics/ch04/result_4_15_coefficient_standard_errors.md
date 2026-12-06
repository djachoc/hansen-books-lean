[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.15 coefficient standard errors)

**Depends on:** Definition 4.2, Definition (4.13 homoskedastic covariance matrix estimator), Definition (4.11 bias-corrected error variance estimator)

**Regime.** deterministic calculation from the classical homoskedastic covariance matrix estimator; inherited: Assumption 4.3

**Delivers.** coefficient standard errors as functions of the residual standard deviation and inverse design matrix

**Statement.**
When the classical covariance matrix estimator (4.35) is used the standard error takes the simple form

$$
    s\left(\widehat{\beta} _ {j}\right)=s \sqrt{\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] _ {j j}} . \qquad (4.42)
$$

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{0}=\left(𝑿^{\prime} 𝑿\right)^{-1} s^{2} . \qquad (4.35)
$$

**Proof.**
When $\beta$ is a vector with estimator $\widehat{\beta}$ and covariance matrix estimator $\widehat{𝑽} _ {\widehat{\beta}}$, standard errors for individual elements are the square roots of the diagonal elements of $\widehat{𝑽} _ {\widehat{\beta}}$. That is,

$$
    s\left(\widehat{\beta} _ {j}\right)=\sqrt{\widehat{𝑽} _ {\widehat{\beta} _ {j}}}=\sqrt{\left[\widehat{𝑽} _ {\widehat{\beta}}\right] _ {j j}} .
$$

**Note (addendum).** Mathematical completion: Requires $n \gt k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$: then $s^{2} \ge 0$ has $s := \sqrt{s^{2}} \ge 0$ and $(𝑿'𝑿)^{-1} \gt 𝟎$ has strictly positive diagonal entries $[(𝑿'𝑿)^{-1}] _ {jj} = 𝒆 _ {j}'(𝑿'𝑿)^{-1}𝒆 _ {j} \gt 0$ (`Theorem A.4` item 2), so $\sqrt{s^{2}[(𝑿'𝑿)^{-1}] _ {jj}} = s\sqrt{[(𝑿'𝑿)^{-1}] _ {jj}}$ (since $\sqrt{s^{2}} = \vert s\vert = s \ge 0$). Moreover, when $𝑿$ contains an intercept ($k \ge 2$) and regressor $j$ is non-constant, partitioning $𝑿$ via `Theorem 3.4` and `Result (A.6 partitioned matrix inverse)` (Horn and Johnson (2012, Section 0.8.5)) expresses $[(𝑿'𝑿)^{-1}] _ {jj} = \bigl[\sum _ {i=1}^{n}(X _ {ji} - \bar{X} _ {j})^{2}(1 - R _ {j}^{2})\bigr]^{-1}$, where $R _ {j}^{2} \in [0, 1)$ is the $R^{2}$ from regressing regressor $j$ on the remaining $k - 1$ regressors, giving $s(\widehat{\beta} _ {j}) = \frac{s}{\sqrt{\sum _ {i=1}^{n}(X _ {ji} - \bar{X} _ {j})^{2}}(1 - R _ {j}^{2})^{1/2}}$.

**Note.** Section 4.15 applies the diagonal-entry rule immediately before (4.42). Section 4.15 Standard Errors. Source passage: Ch_04/Ch_04.md, lines 981-985; proof lines 975-979; manuscript p. 116.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L2166-L2188)
