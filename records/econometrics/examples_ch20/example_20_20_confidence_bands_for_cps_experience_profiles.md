[Econometrics: records](../README.md) / [`examples_ch20`](README.md)

### Example (20.20 confidence bands for CPS experience profiles)

**Depends on:** Example (Section 20.3 Illustrating Polynomial Regression), Example (20.17 cross-validation for CPS experience profiles), Definition (20.18 conditional variance and HC3 standard error), Definition (20.20 pointwise confidence interval)

**Statement.**
To illustrate, Figure 20.7 plots polynomial estimates of the regression of $\log$ (wage) on experience using the selected estimates from Figure 20.1, plus 95\% confidence bands. Panel (a) plots the estimate for the subsample of white women using $p=5$. Panel (b) plots the estimate for the subsample of Black women using $p=3$. The standard errors are calculated using the formula (20.33). You can see that the confidence bands widen at the boundaries. The confidence bands are tight for the larger subsample of white women, and significantly wider for the smaller subsample of Black women. Regardless, both plots indicate that the average wage rises for experience levels up to about 20 years and then flattens for experience levels above 20 years.

*[Figure 20.7: image not reproduced; see manuscript p. 728.]*
Figure 20.7: Polynomial Estimates with $95 {\char"25}$ Confidence Bands

**Referenced equations:**

$$
    \widehat{V} _ {K}(x)=X _ {K}(x)^{\prime}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {K i} X _ {K i}^{\prime} \mkern0mu \tilde{e} _ {K i}^{2}\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} X _ {K}(x) . \qquad (20.33)
$$

**Note (addendum).** Mathematical completion: Although Figure 20.7 captions the intervals as "95% confidence bands", they are constructed via `Definition (20.20 pointwise confidence interval)` using the scalar normal critical value $z _ {0.975} \approx 1.96$ and the HC3 standard error $\sqrt{\widehat{V} _ {K}(x)}$ from (20.33), so under `Theorem 20.10` (with undersmoothed orders $p = 5$ and $p = 3$ chosen strictly above the CV minimizers $p = 3$ and $p = 2$) they deliver asymptotic $95{\char"25}$ *pointwise* coverage at each fixed experience level $x$, not $95{\char"25}$ *simultaneous* coverage over the entire curve $x \in [0, 45]$ (simultaneous bands require replacing ${1.96}$ by the larger supremum quantile of $\vert\eta _ {K}^{\ast}(x)\vert$ from `Result (20.21 Gaussian strong approximation for series process)`). Analytically, the pronounced boundary flaring reflects two compounding factors in $\widehat{V} _ {K}(x) \asymp \frac{\sigma^{2}(x)}{n}\zeta _ {K}(x)^{2}$: polynomial Legendre endpoint growth $\zeta _ {K}(x) = O(K)$ versus $O(K^{1/2})$ in the interior (`Example (20.9 normalized regressor length under uniform X)`), amplified by sparser upper-tail CPS sample density $f(x)$ at high experience.

**Note.** Plots polynomial experience profiles with HC3 pointwise 95% confidence bands for white women ($p = 5$) and Black women ($p = 3$) in cps09mar. Section 20.20 Confidence Bands. Source passage: Ch_20/Ch_20.md, lines 737-740; manuscript p. 728.
