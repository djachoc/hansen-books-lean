[Econometrics: records](../README.md) / [`examples_ch20`](README.md)

### Example (20.17 cross-validation for CPS experience profiles)

**Depends on:** Example (Section 20.3 Illustrating Polynomial Regression), Definition (20.17 cross-validation criterion)

**Statement.**
To illustrate, in Figure 20.6 we plot the cross-validation functions for the polynomial regression estimates from Figure 20.1. The lowest point marks the polynomial order which minimizes the cross-validation function. In panel (a) we plot the CV function for the sub-sample of white women. Here we see that the CV-selected order is $p=3$, a cubic polynomial. In panel (b) we plot the CV function for the sub-sample of Black women, and find that the CV-selected order is $p=2$, a quadratic. As expected from visual examination of Figure 20.1, the selected model is more parsimonious for panel (b), most likely because it has a substantially smaller sample size. What may be surprising is that even for panel (a), which has a large sample and smooth estimates, the CV-selected model is still relatively parsimonious.

A user who desires a reduced bias estimator might increase the polynomial orders to $p=4$ or even $p=5$ for the subsample of white women and to $p=3$ or $p=4$ for the subsample of Black women. Both CV functions are relatively similar across these values.

*[Figure 20.6: image not reproduced; see manuscript p. 726.]*
Figure 20.6: Cross-Validation Functions for Polynomial Estimates of Experience Profile

**Note (addendum).** Mathematical completion: Under Li (1987, Theorem 2.1) (`Definition (20.17 cross-validation criterion)`), the CV-minimizing orders ($p = 3, K = 4$ for white women, $n = 4682$; $p = 2, K = 3$ for Black women, $n = 517$) asymptotically balance integrated squared bias $\delta _ {K}^{2} \asymp K^{-2\alpha}$ against integrated variance $\sigma^{2}K/n$, scaling as $K _ {\text{CV}} \asymp n^{1/(2\alpha + 1)}$ (growing slowly with $n$: a ${9.06}$-fold sample-size ratio ${4682}/517$ raises $n^{1/5}$ by only $9.06^{1/5} \approx 1.55$, matching $K _ {\text{CV}}$ rising from ${3}$ to ${4}$). Crucially, at $K _ {\text{CV}} \asymp n^{1/(2\alpha + 1)}$ the studentized pointwise bias $\sqrt{n}r _ {K}(x)/V _ {K}^{1/2}(x)$ does *not* vanish asymptotically, so increasing $p$ from ${3}$ to ${4}$ or ${5}$ (panel (a)) and from ${2}$ to ${3}$ or ${4}$ (panel (b))—as done in Figure 20.7 of `Example (20.20 confidence bands for CPS experience profiles)`—implements the explicit undersmoothing required by `Theorem 20.10` ($n\delta _ {K}^{\ast2} \to 0$) at negligible ISE cost because $K \mapsto \mathop{\mathrm{ISE}}\nolimits(K)$ is flat above its minimum.

**Note.** Applies polynomial cross-validation to the cps09mar college-educated women subsamples from Section 20.3, selecting $p = 3$ (cubic) for white women and $p = 2$ (quadratic) for Black women. Section 20.17 Cross-Validation Model Selection. Source passage: Ch_20/Ch_20.md, lines 629-634; manuscript p. 725-726.

**Note (references).** (1) Li, Ker-Chau (1987): “Asymptotic optimality for $C _ p$, $C _ L$, cross-validation and generalized cross-validation: Discrete Index Set,” *Annals of Statistics*, 15, 958-975. · [DOI 10.1214/aos/1176350486](https://doi.org/10.1214/aos/1176350486)
