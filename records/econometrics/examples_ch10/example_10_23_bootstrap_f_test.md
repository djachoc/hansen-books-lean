[Econometrics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.23 bootstrap F test)

**Depends on:** Procedure (10.23 bootstrap criterion test)

**Statement.**
Special cases of criterion-based tests are minimum distance tests, F tests, and likelihood ratio tests. Take the F test for a linear hypothesis $𝑹^{\prime} \beta=\theta _ {0}$. The $F$ statistic is

$$
    \mathrm{F}=\frac{\left(\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}\right) / q}{\widehat{\sigma}^{2} /(n-k)}
$$

where $\widehat{\sigma}^{2}$ is the unrestricted estimator of the error variance, $\widetilde{\sigma}^{2}$ is the restricted estimator, $q$ is the number of restrictions and $k$ is the number of estimated coefficients. The bootstrap version of the $F$ statistic is

$$
    \mathrm{F}^{\ast}=\frac{\left(\widetilde{\sigma}^{\ast 2}-\widehat{\sigma}^{\ast 2}\right) / q}{\widehat{\sigma}^{\ast 2} /(n-k)}
$$

where $\widehat{\sigma}^{\ast 2}$ is the unrestricted estimator on the bootstrap sample, and $\widetilde{\sigma}^{\ast 2}$ is the restricted estimator which imposes the restriction $\widehat{\theta}=𝑹^{\prime} \widehat{\beta}$.

**Note (printed slip).** The last sentence says that the restricted bootstrap estimator “imposes the restriction $\widehat{\theta}=𝑹^{\prime} \widehat{\beta}$”. That equation defines $\widehat{\theta}$. The restriction imposed on the bootstrap sample is $𝑹^{\prime} \beta=\widehat{\theta}$, with $\widehat{\theta}=𝑹^{\prime} \widehat{\beta}$: the linear case of the constraint $r(\beta)=r(\widehat{\beta})$ used for the bootstrap criterion statistic.

**Note (addendum).** Mathematical completion: Under homoskedastic errors $𝔼[e _ i^2 \mid X _ i] = \sigma^2 \gt 0$ and `Assumption 7.2` with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$, $q\mathrm{F} \xrightarrow{d} \chi _ q^2$ and $q\mathrm{F}^\ast \xrightarrow{d^\ast} \chi _ q^2$ is asymptotically pivotal (giving an $o(n^{-1})$ size refinement under smooth-function + Cramér conditions), whereas under conditional heteroskedasticity $𝔼[e _ i^2 \mid X _ i] = \sigma^2(X _ i)$, the classical homoskedastic $F$ statistic converges to a non-pivotal weighted chi-squared $\frac{1}{\sigma^2}\sum _ {j=1}^q \lambda _ j \chi _ {1,j}^2 \neq F _ {q, \infty}$, yet under the **pairs bootstrap** (`Procedure (10.23 bootstrap criterion test)`), $q\mathrm{F}^\ast$ converges in $d^\ast$ to the *same* weighted chi-squared law $\frac{1}{\sigma^2}\sum _ {j=1}^q \lambda _ j \chi _ {1,j}^2$ and is therefore **first-order robust to heteroskedasticity** even though $\mathrm{F}$ itself is unstudentized for heteroskedasticity (though a heteroskedasticity-robust Wald statistic `Procedure (10.22 bootstrap Wald test)` is needed to restore asymptotic pivotality and higher-order refinement!).

**Note.** Section 10.23 Criterion-Based Bootstrap Tests. Source passage: Ch_10/Ch_10.md, lines 1322-1334; manuscript p. 290.
