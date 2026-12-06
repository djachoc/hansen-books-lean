<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch20.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 11 entries (11 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (Section 20.3 Illustrating Polynomial Regression)

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.2 polynomial regression model)

**Statement.**
Consider the cps09mar dataset and a regression of $\log$ (wage) on experience for women with a college education (education=16), separately for white women and Black women. The classical Mincer model uses a quadratic in experience. Given the large sample sizes ( 4682 for white women and 517 for Black women) we can consider higher order polynomials. In Figure 20.1 we plot least squares estimates of the CEFs using polynomials of order 2, 4, 8, and 12.

Examine panel (a) which shows the estimates for the sub-sample of white women. The quadratic specification appears mis-specified with a shape noticably different from the other estimates. The difference between the polynomials of order 4, 8, and 12 is relatively minor, especially for experience levels below 20.

Now examine panel (b) which shows the estimates for the sub-sample of Black women. This panel is quite different from panel (a). The estimates are erratic and increasingly so as the polynomial order increases. Assuming we are expecting a concave (or nearly concave) experience profile the only estimate which satisfies this is the quadratic.

Why the difference between panels (a) and (b)? The most likely explanation is the different sample sizes. The sub-sample of Black women has much fewer observations so the CEF is much less precisely estimated, giving rise to the erratic plots. This suggests (informally) that it may be preferred to use a smaller polynomial order $p$ in the second sub-sample, or equivalently to use a larger $p$ when the sample size $n$ is larger. The idea that model complexity - the number of coefficients $K$ - should vary with sample size $n$ is an important feature of series regression.

The erratic nature of the estimated polynomial regressions in Figure 20.1(b) is a common feature of higher-order estimated polynomial regressions. Better results can sometimes be obtained by a spline regression which is described in Section 20.5.

*[Figure 20.1: image not reproduced; see manuscript p. 709.]*
Figure 20.1: Polynomial Estimates of Experience Profile

**Note (addendum).** Mathematical completion: With experience recorded in integer years $\lbrace0, 1, \dots, x _ {\max}\rbrace$ ($x _ {\max} \ge 45$), the design matrix $𝑿 _ {K}$ for polynomial orders $p \in \lbrace2, 4, 8, 12\rbrace$ ($K = p + 1 \le 13$) has full column rank $K$ whenever at least ${13}$ distinct experience values appear in each subsample (`Definition (20.2 polynomial regression model)`). Unscaled experience powers $X _ {i}^{12}$ reach $45^{12} \approx 6.89 \times 10^{19}$, making $𝑿 _ {K}^{\prime}𝑿 _ {K}$ severely ill-conditioned in floating-point arithmetic; rescaling experience onto $[-1, 1]$ or expanding in Legendre polynomials leaves the exact OLS curve $\widehat{m} _ {K}(x)$ algebraically invariant by `Definition (20.2 basis transformations and linear series expansion)`, whereas the erratic oscillations for $p = 8$ and $p = 12$ in panel (b) ($n = 517$) versus panel (a) ($n = 4682$) reflect genuine Runge-type boundary variance inflation $\mathop{\mathrm{var}}\nolimits(\widehat{m} _ {K}(x) \mid 𝑿) \asymp \frac{\sigma^{2}(x)}{n}\zeta _ {K}(x)^{2}$ (`Example (20.9 normalized regressor length under uniform X)`), where at $p = 12$ ($K = 13$) the uniform-design endpoint factor $\zeta _ {13}^{2}/n = 169/517 \approx 0.327$ is nearly an order of magnitude larger than $169/4682 \approx 0.036$.

**Note.** Empirical illustration on the cps09mar dataset comparing polynomial orders $p = 2, 4, 8, 12$ for $\log(\text{wage})$ on experience among college-educated white women ($n = 4682$) and Black women ($n = 517$), motivating complexity $K$ growing with sample size $n$. Section 20.3 Illustrating Polynomial Regression. Source passage: Ch_20/Ch_20.md, lines 105-116; manuscript p. 709.

---

### Example (Section 20.6 Illustrating Spline Regression)

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.5 spline regression model and sieve basis), Example (Section 20.3 Illustrating Polynomial Regression)

**Statement.**
In Section 20.3 we illustrated regressions of log(wage) on experience for white and Black women with a college education. Now we consider a similar regression for Black men with a college education, a sub-sample with 394 observations.

We use a quadratic spline with four knots at experience levels of 10, 20, 30, and 40. This is a regression model with seven coefficients. The estimated regression function is displayed in Figure 20.2(a). An estimated $6{ }^{\text {th }}$ order polynomial regression is also displayed for comparison (a $6{ }^{\text {th }}$ order polynomial is an appropriate comparison because it also has seven coefficients).

While the spline is a quadratic over each segment, what you can see is that the first two segments (experience levels between 0-10 and 10-20 years) are essentially linear. Most of the curvature occurs in the third and fourth segments (20-30 and 30-40 years) where the estimated regression function peaks and twists into a negative slope. The estimated regression function is smooth.

A quadratic or cubic spline is useful when it is desired to impose smoothness as in Figure 20.2(a). In contrast, a linear spline is useful when it is desired to allow for sharp changes in slope.

To illustrate we consider the data set CHJ2004 which is a sample of 8684 urban Phillipino households from Cox, B. E. Hansen, and Jimenez (2004). This paper studied the crowding-out impact of a family's income on non-governmental (e.g., extended family) income transfers ${ }^{3}$. A model of altruistic transfers predicts that extended families will make gifts (transfers) when the recipient family's income is sufficiently low, but will not make transfers if the recipient family's income exceeds a threshold. A pure altruistic model predicts that the regression of transfers received on family income should have a slope of -1 up to this threshold and be flat above this threshold. We estimated this regression (including the same controls as the authors ${ }^{4}$ ) using a linear spline with knots at 10000, 20000, 50000, 100000, and 150000 pesos. These knots were selected to give flexibility for low income levels where there are more observations. This model has a total of 22 coefficients.

*[Figure 20.2: image not reproduced; see manuscript p. 713.]*
Figure 20.2: Spline Regression Estimates

The estimated regression function (as a function of household income) is displayed in Figure 20.2(b). For the first two segments (incomes levels below 20000 pesos) the regression function is negatively sloped as predicted with a slope about -0.7 from 0 to 10000 pesos, and -0.3 from 10000 to 20000 pesos. The estimated regression function is effectively flat for income levels above 20000 pesos. This shape is consistent with the pure altruism model. A linear spline model is particularly well suited for this application as it allows for discontinuous changes in slope.

Linear spline models with a single knot have been recently popularized by Card, Lee, Pei, and Weber (2015) with the label **regression kink design**.

**Note (addendum).** Mathematical completion: Both parameter counts match `Definition (20.5 spline regression model and sieve basis)` ($K = p + 1 + N$): in Figure 20.2(a), the quadratic spline ($p = 2$) with $N = 4$ interior knots ${\lbrace10, 20, 30, 40\rbrace}$ has $K = 2 + 1 + 4 = 7$ coefficients (identical to the $6^{\text{th}}$-order polynomial's ${6} + 1 = 7$ coefficients) and belongs to $C^{1}(ℝ)$ (`Theorem A.1`), while in Figure 20.2(b) the linear spline ($p = 1$) with $N = 5$ knots ${\lbrace10000, 20000, 50000, 100000, 150000\rbrace}$ has ${1} + 1 + 5 = 7$ spline coefficients plus ${15}$ household control variables (`Definition (20.22 partially linear series model)`, variables 12–26 in `Exercise 20.17`) for ${7} + 15 = 22$ total coefficients. In the single-knot Regression Kink Design ($Y = \beta _ {0} + \beta _ {1}(X - \tau) + \beta _ {2}(X - \tau) _ {+} + e$) cited from Card, Lee, Pei, and Weber (2015), $\beta _ {2} = \lim _ {x \downarrow \tau}m^{\prime}(x) - \lim _ {x \uparrow \tau}m^{\prime}(x)$ measures the exact jump in slope across the policy threshold $\tau$ while preserving continuity of $m$ at $\tau$.

**Note.** Empirical illustrations fitting (a) a 4-knot quadratic spline vs $6^{\text{th}}$-order polynomial (both $K = 7$) for $\log(\text{wage})$ on experience among college-educated Black men in cps09mar ($n = 394$), and (b) a 5-knot linear spline with controls for private transfers on household income in CHJ2004 ($n = 8684$), closing with a reference to the term regression kink design (Card, Lee, Pei, and Weber, 2015). Section 20.6 Illustrating Spline Regression. Source passage: Ch_20/Ch_20.md, lines 229-244; manuscript p. 712-713.

**Note (references).** (1) Card, David, David S. Lee, Zhuan Pei, and Andrea Weber (2015): “Inference on causal effects in a generalized regression kink design,” *Econometrica*, 83, 2453-2483. · [DOI 10.3982/ECTA11224](https://doi.org/10.3982/ECTA11224) (2) Cox, Donald, Bruce E. Hansen, and Emmanuel Jimenez (2004): “How responsive are private transfers to income? Evidence from a laissez-faire economy,” *Journal of Public Economics*, 88, 2193-2219. · [DOI 10.1016/s0047-2727(03)00069-0](https://doi.org/10.1016/s0047-2727%2803%2900069-0)

---

### Example (20.7 polynomial weight function under uniform X)

**Depends on:** Definition (20.2 polynomial regression model), Definition (20.7 series weight functions and kernel representation)

**Statement.**
*[Figure 20.3: image not reproduced; see manuscript p. 714.]*
Figure 20.3: Kernel Representation of Polynomial Weight Function

Take the case $X \sim U[0,1]$. In Figure 20.3 we plot the weight function $w _ {K}(x, u)$ as a funtion of $u$ for $x=$ 0.5 (panel (a)) and $x=0.25$ (panel (b)) for $p=4,8,12$ in panel (a) and $p=4,12$ in panel (b). First, examine panel (a). Here you can see that the weight function $w(x, u)$ is symmetric in $u$ about $x$. For $p=4$ the weight function appears similar to a quadratic in $u$, and as $p$ increases the weight function
concentrates its main weight around $x$. However, the weight function is not non-negative. It is quite similar in shape to what are known as higher-order (or bias-reducing) kernels, which were not reviewed in the previous chapter but are part of the kernel estimation toolkit. Second, examine panel (b). Again the weight function is maximized at $x$, but now it is asymmetric in $u$ about the point $x$. Still, the general features from panel (a) carry over to panel (b). Namely, as $p$ increases the polynomial estimator puts most weight on observations for which $X$ is close to $x$ (just as for kernel regression), but is different from conventional kernel regression in that the weight function is not non-negative. Qualitatively similar plots are obtained for spline regression.

**Note (addendum).** Mathematical completion: Under $X \sim U[0, 1]$, orthonormalizing $X _ {K}(u) = (1, u, \dots, u^{p})^{\prime}$ ($K = p + 1$) gives the shifted Legendre basis $\phi _ {j}(u) = \sqrt{2j + 1}\thinspace p _ {j}(2u - 1)$ ($j = 0, \dots, p$) and the closed-form Christoffel-Darboux reproducing kernel $w _ {K}(x, u) = \sum _ {j=0}^{p}(2j + 1)p _ {j}(2x - 1)p _ {j}(2u - 1) = \frac{p + 1}{2}\frac{p _ {p+1}(2x - 1)p _ {p}(2u - 1) - p _ {p}(2x - 1)p _ {p+1}(2u - 1)}{x - u}$ for $u \ne x$ (with $w _ {K}(x, x) = \zeta _ {K}(x)^{2}$). Crucially, the prose claim on panel (b) ($x = 0.25$) that "Again the weight function is maximized at $x$" is **strictly false** for $u \mapsto w _ {K}(x, u)$ whenever $x \ne 0.5$: by symmetry $w _ {K}(x, u) = w _ {K}(u, x)$, differentiating $w _ {K}(x, x) = \zeta _ {K}(x)^{2}$ yields $\frac{\partial}{\partial u}w _ {K}(x, u)\big\vert _ {u=x} = \frac{1}{2}\frac{d}{dx}[\zeta _ {K}(x)^{2}]$. At $x = 0.5$ (panel (a)), midpoint symmetry forces $\frac{d}{dx}[\zeta _ {K}(0.5)^{2}] = 0$ and for $p = 4$ ($K = 5$), $u = 0.5$ uniquely maximizes $w _ {5}(0.5, u)$ at $w _ {5}(0.5, 0.5) = \frac{225}{64} = 3.515625$; by contrast, at $x = 0.25$ (panel (b)), $w _ {5}(0.25, 0.25) = \frac{64225}{16384} \approx 3.9200$ has nonzero slope $\frac{\partial}{\partial u}w _ {5}(0.25, u)\big\vert _ {u=0.25} = -\frac{7125}{1024} \approx -6.958 \ne 0$ and the global maximum over $u \in [0, 1]$ occurs strictly to the left at $u \approx 0.2126$ where $w _ {5}(0.25, u) \approx 4.0567 \gt 3.9200$ (similarly for $p = 12$, $w _ {13}(0.25, 0.25) \approx 9.7737 \lt \max _ {u \in [0, 1]}w _ {13}(0.25, u) \approx 9.7769$ at $u \approx 0.2515$)! What *is* uniquely maximized at $u = x$ for every $x \in [0, 1]$ is the Cauchy-Schwarz-normalized correlation $w _ {K}(x, u)/(\zeta _ {K}(x)\zeta _ {K}(u)) \le 1$.

**Note.** Illustrates the deterministic polynomial weight function $w _ K(x, u)$ for $X \sim U[0, 1]$ at $x = 0.5$ and $x = 0.25$ across orders $p = 4, 8, 12$, showing local concentration around $u = x$ and negative side lobes analogous to higher-order kernels. Section 20.7 The Global/Local Nature of Series Regression. Source passage: Ch_20/Ch_20.md, lines 266-267, 275-276; manuscript p. 714-715.

---

### Example (20.9 normalized regressor length under uniform X)

**Depends on:** Definition (20.9 normalized regressor length), Theorem 20.3

**Statement.**
To illustrate, we plot in Figure 20.4 the values $\zeta _ {K}(x)$ for the case $X \sim U[0,1]$. We plot $\zeta _ {K}(x)$ for a polynomial of degree $p=9$ and a quadratic spline with $N=7$ knots (both satisfy $K=10$ ). You can see that the values of $\zeta _ {K}(x)$ are close to 3 for both basis transformations and most values of $x$, but $\zeta _ {K}(x)$ increases sharply for $x$ near the boundary. The maximum values are $\zeta _ {K}=10$ for the polynomial and $\zeta _ {K}=7.4$ for the quadratic spline. While Theorem 20.3 shows the two have different rates for large $K$, we see for moderate $K$ that the differences are relatively minor.

*[Figure 20.4: image not reproduced; see manuscript p. 718.]*
Figure 20.4: Normalized Regressor Length

**Note (addendum).** Mathematical completion: Under $X \sim U[0, 1]$ with $K = 10$, for the $\text{degree-}{9}$ polynomial ($p = 9$), shifted Legendre orthonormalization gives $\zeta _ {10}(x) = \bigl(\sum _ {j=0}^{9}(2j + 1)p _ {j}(2x - 1)^{2}\bigr)^{1/2}$, whose exact boundary value at $x \in \lbrace0, 1\rbrace$ ($\vert p _ {j}(\pm 1)\vert = 1$) is $\zeta _ {10}(0) = \zeta _ {10}(1) = \bigl(\sum _ {j=0}^{9}(2j + 1)\bigr)^{1/2} = \sqrt{10^{2}} = 10$—matching the reported $\zeta _ {K} = 10$ identically—while in the interior $x \in (0, 1)$ Bernstein's Legendre inequality $(1 - u^{2})^{1/4}\vert p _ {j}(u)\vert \lt \sqrt{2/(\pi j)}$ implies $\zeta _ {K}(x) \sim \bigl(\frac{K}{\pi\sqrt{x(1 - x)}}\bigr)^{1/2} = O(K^{1/2})$ (at $x = 0.5$, exact evaluation gives $\zeta _ {10}(0.5) = \frac{315}{128} \approx 2.4609$). For the quadratic spline ($p = 2$) with $N = 7$ interior knots ($K = 2 + 1 + 7 = 10$), exact Gauss-Legendre integration of $𝑸 _ {10} = \int _ {0}^{1}X _ {10}(u)X _ {10}(u)^{\prime}\thinspace du$ with equally spaced interior knots $\lbrace1/8, 2/8, \dots, 7/8\rbrace$ yields boundary maximum $\zeta _ {10}(0) = \zeta _ {10}(1) \approx 7.31$ (and ${\approx 7.4}$ under slightly wider interior knot placement), illustrating `Theorem 20.3`: both bases hover near $\sqrt{K} \approx 3.16$ across the interior, while as $K \to \infty$ the boundary ratio $\zeta _ {K}^{\text{poly}}/\zeta _ {K}^{\text{spline}} \asymp K^{1/2}$ diverges.

**Note.** Compares $\zeta _ K(x)$ under $X \sim U[0, 1]$ for a degree-9 polynomial and a 7-knot quadratic spline (both $K = 10$), illustrating sharp boundary inflation ($\zeta _ K = 10$ vs ${7.4}$). Section 20.9 Regressor Bounds. Source passage: Ch_20/Ch_20.md, lines 398-401; manuscript p. 718.

---

### Example (20.12 ISE rate bounds for finite n)

**Depends on:** Theorem 20.7

**Statement.**
To illustrate, Figure 20.5 displays the ISE rate bounds $K^{-4}+K / n$ as a function of $K$ for $n=10,30,150$. The filled circles mark the ISE-minimizing $K$, which are $K=2,3$, and 4 for the three functions. Notice that the ISE functions are steeply downward sloping for small $K$ and nearly flat for large $K$ (when $n$ is large). This is because the bias term $K^{-4}$ dominates for small values of $K$ while the variance term $K / n$ dominates for large values of $K$ and the latter flattens as $n$ increases.

*[Figure 20.5: image not reproduced; see manuscript p. 722.]*
Figure 20.5: Integrated Squared Error

**Note (addendum).** Mathematical completion: Treating $g _ {n}(K) := K^{-4} + K/n$ (corresponding to $\alpha = 2$ in (20.25) with unit leading constants) on $(0, \infty)$, $g _ {n}^{\prime\prime}(K) = 20K^{-6} \gt 0$ shows $g _ {n}$ is strictly convex with unique continuous minimizer $K^{\ast}(n) = (4n)^{1/5}$ where $g _ {n}^{\prime}(K^{\ast}) = -4(K^{\ast})^{-5} + n^{-1} = 0$. For $n = 10, 30, 150$, $K^{\ast}(n) = (40)^{1/5} \approx 2.091$, $(120)^{1/5} \approx 2.605$, and $(600)^{1/5} \approx 3.594$; because $g _ {n}$ is strictly convex, the unique integer minimizer over $K \in ℤ _ {\ge 1}$ must be either $\lfloor K^{\ast}(n)\rfloor$ or $\lceil K^{\ast}(n)\rceil$, and direct evaluation confirms $g _ {10}(2) = 0.2625 \lt g _ {10}(3) \approx 0.3123$ ($\widehat{K} = 2$), $g _ {30}(3) \approx 0.11235 \lt g _ {30}(2) \approx 0.12917$ ($\widehat{K} = 3$), and $g _ {150}(4) \approx 0.03057 \lt g _ {150}(3) \approx 0.03235$ ($\widehat{K} = 4$), matching all three marked points in Figure 20.5.

**Note.** Plots the bias-variance bound $K^{-4} + K / n$ against $K$ for $n = 10, 30, 150$, showing ISE-minimizing orders $K = 2, 3, 4$. Section 20.12 Convergence Rate. Source passage: Ch_20/Ch_20.md, lines 521-521, 527-528; manuscript p. 721-722.

---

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

---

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

---

### Example (20.26 cubic reduced form and NPIV identification)

**Depends on:** Definition (20.26 NPIV model and series 2SLS estimator)

**Statement.**
For example, suppose we use a polynomial basis with $K=L=3$. Then the reduced form system (ignoring intercepts) is

$$
    \left[\begin{array}{c}
    X \cr
    X^{2} \cr
    X^{3}
    \end{array}\right]=\left[\begin{array}{lll}
    \Gamma _ {11} & \Gamma _ {21} & \Gamma _ {31} \cr
    \Gamma _ {12} & \Gamma _ {22} & \Gamma _ {32} \cr
    \Gamma _ {13} & \Gamma _ {13} & \Gamma _ {23}
    \end{array}\right]\left[\begin{array}{c}
    Z \cr
    Z^{2} \cr
    Z^{3}
    \end{array}\right]+\left[\begin{array}{l}
    u _ {1} \cr
    u _ {2} \cr
    u _ {3}
    \end{array}\right] . \qquad (20.36)
$$

This is modeling the conditional mean of $X, X^{2}$, and $X^{3}$ as linear functions of $Z, Z^{2}$, and $Z^{3}$.

To understand if the coefficient $\beta _ {K}$ is identified it is useful to consider the simple reduced form equation $X=\gamma _ {0}+\gamma _ {1} Z+u$. Assume that $\gamma _ {1} \neq 0$ so that the equation is strongly identified and assume for simplicity that $u$ is independent of $Z$ with mean zero and variance $\sigma _ {u}^{2}$. The identification properties of the
reduced form are invariant to rescaling and recentering $X$ and $Z$ so without loss of generality we can set $\gamma _ {0}=0$ and $\gamma _ {1}=1$. Then we can calculate that the coefficient matrix in (20.36) is

$$
    \left[\begin{array}{lll}
    \Gamma _ {11} & \Gamma _ {21} & \Gamma _ {31} \cr
    \Gamma _ {12} & \Gamma _ {22} & \Gamma _ {32} \cr
    \Gamma _ {13} & \Gamma _ {13} & \Gamma _ {23}
    \end{array}\right]=\left[\begin{array}{ccc}
    1 & 0 & 0 \cr
    0 & 1 & 0 \cr
    3 \sigma _ {u}^{2} & 0 & 1
    \end{array}\right] .
$$

Notice that this is lower triangular and full rank. It turns out that this property holds for any values of $K=L$ so the coefficient matrix in (20.36) is full rank for any choice of $K=L$. This means that identification of the coefficient $\beta _ {K}$ is strong if the reduced form equation for $X$ is strong. Thus to check the identification condition for $\beta _ {K}$ it is sufficient to check the reduced form equation for $X$. A critically important caveat, however, as discussed in the following section, is that identification of $\beta _ {K}$ does not mean that the structural function $m(x)$ is identified.

**Note (printed slip).** In both (20.36) and the evaluated ${3 \times 3}$ matrix below it, the third row of $\Gamma _ K^{\prime}$ prints $(\Gamma _ {13}, \Gamma _ {13}, \Gamma _ {23})$; read $(\Gamma _ {13}, \Gamma _ {23}, \Gamma _ {33})$.

**Note (addendum).** Mathematical completion: Under $X = Z + u$ with $u$ independent of $Z$, $𝔼[u] = 0$, $𝔼[u^{2}] = \sigma _ {u}^{2}$, and $𝔼[u^{3}] = \mu _ {3}$, exact conditional moments are $𝔼[X \mid Z] = Z$, $𝔼[X^{2} \mid Z] = \sigma _ {u}^{2} + Z^{2}$, and $𝔼[X^{3} \mid Z] = \mu _ {3} + 3\sigma _ {u}^{2}Z + Z^{3}$. Because $\sigma _ {u}^{2} \gt 0$ (whenever $X$ has endogenous noise) and possibly $\mu _ {3} \ne 0$, $𝔼[X^{2} \mid Z]$ and $𝔼[X^{3} \mid Z]$ are *not* linear combinations of $(Z, Z^{2}, Z^{3})$ without a constant! Rather, the displayed ${3 \times 3}$ matrix $\bigl(\substack{1\cr 0\cr 3\sigma _ {u}^{2}}\mkern4mu \substack{0\cr 1\cr 0}\mkern4mu \substack{0\cr 0\cr 1}\bigr)$ is the exact ${3 \times 3}$ **slope submatrix** (equivalently the Frisch-Waugh-Lovell demeaned reduced-form matrix after projecting out ${1}$) when an intercept ${1}$ is included in *both* $X _ {K} = (1, X, X^{2}, X^{3})^{\prime}$ and $Z _ {L} = (1, Z, Z^{2}, Z^{3})^{\prime}$ ($K = L = 4$), where $𝔼[X _ {4} \mid Z] = \boldsymbol{\Pi} _ {4}^{\prime}Z _ {4}$ has the exact ${4 \times 4}$ lower-triangular matrix $\boldsymbol{\Pi} _ {4}^{\prime} = \bigl(\substack{1\cr 0\cr \sigma _ {u}^{2}\cr \mu _ {3}}\mkern4mu \substack{0\cr 1\cr 0\cr 3\sigma _ {u}^{2}}\mkern4mu \substack{0\cr 0\cr 1\cr 0}\mkern4mu \substack{0\cr 0\cr 0\cr 1}\bigr)$. More generally, for any polynomial order $p \ge 1$ ($K = L = p + 1$ including ${1}$) under $X = \gamma _ {0} + \gamma _ {1}Z + u$ with $\gamma _ {1} \ne 0$, $u \perp Z$, $𝔼\vert u\vert^{p} \lt \infty$, and $\vert\mathop{\mathrm{supp}}\nolimits(P _ {Z})\vert \ge p + 1$ with $𝔼[Z^{2p}] \lt \infty$ (so $𝑸 _ {ZL} = 𝔼[Z _ {L}Z _ {L}^{\prime}] \gt 0$), binomial expansion gives $𝔼[X^{j} \mid Z] = \sum _ {m=0}^{j}\binom{j}{m}(\gamma _ {0} + \gamma _ {1}Z)^{m}𝔼[u^{j-m}] = \sum _ {\ell=0}^{j}\Pi _ {\ell+1,j+1}Z^{\ell}$ with $\Pi _ {\ell+1,j+1} = 0$ for $\ell \gt j$ and diagonal entries $\Pi _ {j+1,j+1} = \gamma _ {1}^{j}$ ($j = 0, \dots, p$); hence $\boldsymbol{\Pi} _ {p+1}^{\prime}$ is lower triangular with determinant $\prod _ {j=0}^{p}\gamma _ {1}^{j} = \gamma _ {1}^{p(p+1)/2} \ne 0$ (`Theorem A.1`), proving $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {L}X _ {K}^{\prime}]) = \mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZL}\boldsymbol{\Pi} _ {p+1}) = p + 1 = K$ for every $p \ge 1$ (even when $u \sim U[-1, 1]$ fails nonparametric completeness in `Example (20.27 uniform reduced form failing completeness)`, because no nonzero polynomial lies in the periodic kernel $\ker(T)$!).

**Note.** Works out the polynomial reduced-form matrix for $K = L = 3$ under the linear reduced form $X = Z + u$ with $u$ independent of $Z$, showing that $\Gamma _ K^{\prime}$ is lower triangular with unit diagonal and hence full rank for any $K = L$, while cautioning that identification of $\beta _ K$ does not imply identification of $m(x)$. Section 20.26 Nonparametric Instrumental Variables Regression. Source passage: Ch_20/Ch_20.md, lines 895-934; manuscript p. 731-732.

---

### Example (20.27 uniform reduced form failing completeness)

**Depends on:** Definition (20.27 NPIV integral equation and ill-posed inverse problem), Proposition 20.1

**Statement.**
As we stated above, completeness may not be satisfied even if the reduced form relationship is strong. This may be easiest to see by a constructed example ${ }^{9}$. Suppose that the reduced form is $X=Z+u$, $\mathop{\mathrm{var}}\nolimits[Z]=1, u$ is independent of $Z$, and $u$ is distributed $U[-1,1]$. This reduced form equation has $R^{2}=$ 0.75 so is strong. The reduced form conditional density is $f(x \mid z)=1 / 2$ on $[-1+z, 1+z]$. Consider $\delta(x)=\sin (x / \pi)$. We calculate that

$$
    \int \delta(x) f(x \mid z) d x=\int _ {-1+z}^{1+z} \sin (x / \pi) d x=0
$$

for every $z$, because $\sin (x / \pi)$ is periodic on intervals of length 2 and integrates to zero over [-1,1]. This means that equation (20.37) holds ${ }^{10}$ for $m(x)+\sin (x / \pi)$. Thus $m(x)$ is not identified. This is despite the fact that the reduced form equation is strong.

**Referenced equations:**

$$
    \mu(z)=\int m(x) f(x \mid z) d x \qquad (20.37)
$$

**Note (addendum).** The example sets $\delta(x) = \sin(x / \pi)$ under $X = Z + u$ with $u \sim U[-1, 1]$ independent of $Z$, drops the density factor ${1}/2$ in writing $\int \delta(x) f(x \mid z) d x = \int _ {-1+z}^{1+z} \sin(x / \pi) d x$, and claims this integral vanishes for every $z$ because $\sin(x / \pi)$ has period ${2}$. In fact $\sin(x / \pi)$ has period $2 \pi^2$ so $\int _ {-1+z}^{1+z} \sin(x / \pi) d x$ is nonzero in general; the intended 2-periodic perturbation is $\delta(x) = \sin(\pi x)$, for which $\frac{1}{2} \int _ {-1+z}^{1+z} \sin(\pi x) d x = 0$ for all $z$.

**Note (addendum).** Mathematical completion: Under $X = Z + u$ with $\mathop{\mathrm{var}}\nolimits(Z) = 1$, $u \sim U[-1, 1]$ ($𝔼[u] = 0$, $\mathop{\mathrm{var}}\nolimits(u) = \frac{1}{12}(1 - (-1))^{2} = \frac{1}{3}$), and $u \perp Z$, we verify $\mathop{\mathrm{var}}\nolimits(X) = 1 + \frac{1}{3} = \frac{4}{3}$ and population first-stage $R^{2} = \frac{\mathop{\mathrm{var}}\nolimits(𝔼[X \mid Z])}{\mathop{\mathrm{var}}\nolimits(X)} = \frac{\mathop{\mathrm{var}}\nolimits(Z)}{\mathop{\mathrm{var}}\nolimits(X)} = \frac{1}{4/3} = 0.75$. Beyond a single sinusoidal perturbation, the conditional expectation operator $(T\delta)(z) = \frac{1}{2}\int _ {z-1}^{z+1}\delta(x)\thinspace dx = (\delta \ast \frac{1}{2}\mathbb{1} _ {[-1,1]})(z)$ acts in Fourier space via $\widehat{T\delta}(\omega) = \frac{\sin\omega}{\omega}\widehat{\delta}(\omega)$, whose sinc multiplier vanishes at every nonzero integer multiple $\omega = k\pi$ ($k \in ℤ \setminus \lbrace0\rbrace$); consequently, the entire infinite-dimensional space of bounded zero-mean ${2}$-periodic functions $𝒩 := \bigl\lbrace\sum _ {k=1}^{\infty}(a _ {k}\cos(k\pi x) + b _ {k}\sin(k\pi x)) : \sum _ {k=1}^{\infty}(\vert a _ {k}\vert + \vert b _ {k}\vert) \lt \infty\bigr\rbrace$ satisfies $(T\delta)(z) = 0$ identically for all $z \in ℝ$, so bounded, $L^{2}(P _ {X})$-, and $L^{1}(P _ {X})$-completeness all fail despite $R^{2} = 0.75$.

**Note.** Constructed counterexample (attributed in a footnote to Joachim Freyberger) showing that a strong linear first stage ($R^2 = 0.75$) does not imply completeness or nonparametric identification of $m(x)$. Section 20.27 NPIV Identification. Source passage: Ch_20/Ch_20.md, lines 972-978; manuscript p. 733.

---

### Example (20.29 invalid functional-form instrument without excluded Z)

**Depends on:** Definition (20.26 NPIV model and series 2SLS estimator), Proposition 20.1

**Statement.**
Take the simple IV model with one exogenous regressor $X _ {1}$ and one endogenous regressor $X _ {2}$

$$
    \begin{aligned}
    Y & =\beta _ {0}+\beta _ {1} X _ {1}+\beta _ {2} X _ {2}+e \cr
    𝔼\left[e \mid X _ {1}\right] & =0
    \end{aligned}
    \qquad (20.40)
$$

with no additional instruments. Suppose that an enterprising researcher suggests using the instrument $X _ {1}^{2}$ for $X _ {2}$, using the reasoning that the assumptions imply that $𝔼\left[X _ {1}^{2} e\right]=0$ so $X _ {1}^{2}$ is a valid instrument.

The trouble is that the basic model is not nonparametrically identified. If we write (20.40) as a partially linear nonparametric IV problem

$$
    \begin{aligned}
    Y & =m\left(X _ {1}\right)+\beta _ {2} X _ {2}+e \cr
    𝔼\left[e \mid X _ {1}\right] & =0
    \end{aligned}
    \qquad (20.41)
$$

then we can see that this model is not identified. We need a valid excluded instrument $Z$. Since (20.41) is not identified, then (20.40) cannot be viewed as a valid approximation. The apparent identification of (20.40) critically rests on the unknown truth of the linearity in (20.40).

The point of this example is that (20.40) should never be estimated by 2SLS using the instrument $X _ {1}^{2}$ for $X _ {2}$, fundamentally because the nonparametric model (20.41) is not identified.

Another way to describe the mistake is to observe that $X _ {1}^{2}$ is a valid instrument in (20.40) only if it is a valid exclusion restriction from the structural equation (20.40). Viewed in the context of (20.41) we can see that this is a functional form restriction. As stated above, identification based on functional form restrictions alone is highly undesirable because functional form assumptions are dubious.

**Note (addendum).** Mathematical completion: We can exhibit explicit global non-identification of $\beta _ {2}$ in the partially linear conditional-mean model (20.41): assume $𝔼\vert Y\vert + 𝔼\vert X _ {2}\vert \lt \infty$, let $(m _ {0}, \beta _ {2,0})$ satisfy $Y = m _ {0}(X _ {1}) + \beta _ {2,0}X _ {2} + e$ with $𝔼[e \mid X _ {1}] = 0$, and denote $\pi(X _ {1}) := 𝔼[X _ {2} \mid X _ {1}]$. Then for **every** arbitrary scalar $\widetilde{\beta} _ {2} \in ℝ$, defining $\widetilde{m}(X _ {1}) := m _ {0}(X _ {1}) + (\beta _ {2,0} - \widetilde{\beta} _ {2})\pi(X _ {1})$ and $\widetilde{e} := Y - \widetilde{m}(X _ {1}) - \widetilde{\beta} _ {2}X _ {2} = e + (\beta _ {2,0} - \widetilde{\beta} _ {2})(X _ {2} - \pi(X _ {1}))$ yields $𝔼[\widetilde{e} \mid X _ {1}] = 𝔼[e \mid X _ {1}] + (\beta _ {2,0} - \widetilde{\beta} _ {2})(𝔼[X _ {2} \mid X _ {1}] - \pi(X _ {1})) = 0$ almost surely! Thus the identified set for $\beta _ {2}$ under (20.41) is the entire real line $ℝ$: the linear 2SLS estimator using $(1, X _ {1}, X _ {1}^{2})^{\prime}$ converges to $\beta _ {2,0} + \frac{\mathop{\mathrm{cov}}\nolimits(X _ {1}^{2} - \mathop{\mathrm{proj}}\nolimits(X _ {1}^{2} \mid 1, X _ {1}),\thinspace m _ {0}(X _ {1}))}{\mathop{\mathrm{cov}}\nolimits(X _ {1}^{2} - \mathop{\mathrm{proj}}\nolimits(X _ {1}^{2} \mid 1, X _ {1}),\thinspace \pi(X _ {1}))}$ whenever $\pi(X _ {1})$ has a nonzero quadratic projection, equaling $\beta _ {2,0}$ *only* under the untestable dogmatic restriction that $m _ {0}(X _ {1})$ is orthogonal to $X _ {1}^{2} - \mathop{\mathrm{proj}}\nolimits(X _ {1}^{2} \mid 1, X _ {1})$.

**Note.** Demonstrates why instrumenting an endogenous regressor $X _ 2$ with $X _ 1^2$ in $Y = \beta _ 0 + \beta _ 1 X _ 1 + \beta _ 2 X _ 2 + e$ under $𝔼[e \mid X _ 1] = 0$ is invalid: the underlying partially linear nonparametric IV model $Y = m(X _ 1) + \beta _ 2 X _ 2 + e$ lacks an excluded instrument and is unidentified. Section 20.29 Nonparametric vs Parametric Identification. Source passage: Ch_20/Ch_20.md, lines 1013-1039; manuscript p. 734-735.

---

### Example (Section 20.30 Angrist and Lavy 1999)

**Depends on:** Definition (20.19 clustered series regression and CR1 CR3 variance estimators), Definition (20.22 partially linear series model), Definition (20.26 NPIV model and series 2SLS estimator)

**Statement.**
To illustrate nonparametric instrumental variables in practice we follow Horowitz (2011) by extending the empirical work reported in Angrist and Lavy (1999). Their paper is concerned with measuring the causal effect of the number of students in an elementary school classroom on academic achievement. They address this using a sample of 4067 Israeli $4{ }^{\text {th }}$ and $5^{\text {th }}$ grade classrooms. The dependent variable is the classroom average score on an achievement test. Here we consider the reading score avgverb. The explanatory variables are the number of students in the classroom (classize), the number of students in the grade at the school (enrollment), and a school-level index of students' socioeconomic status that the authors call percent disadvantaged. The variables enrollment and disadvantaged are treated as exogenous but classize is treated as endogenous because wealthier schools may be able to offer smaller class sizes.

The authors suggest the following instrumental variable for classsize. Israeli regulations specify that class sizes must be capped at 40. This means that classize should be perfectly predictable from enrollment. If the regulation is followed a school with up to 40 students will have one classroom in the grade and schools with 41-80 students will have two classrooms. The precise prediction is that classsize equals

$$
    p=\frac{\text { enrollment }}{1+\lfloor 1-\text { enrollment/40 }\rfloor} \qquad (20.42)
$$

where $\lfloor a\rfloor$ is the integer part of $a$. Angrist and Lavy use $p$ as an instrumental variable for classize.

They estimate several specifications. We focus on equation (6) from their Table VII which specifies avgverb as a linear function of classize, disadvantaged, enrollment, grade4, and the interaction of classize and disadvantaged, where grade4 is a dummy indicator for $4{ }^{\text {th }}$ grade classrooms. The equation is estimated by instrumental variables, using $p$ and $p \times$ disadvantaged as instruments. The observations are treated as clustered at the level of the school. Their estimates show a negative and statistically significant impact of classsize on reading test scores.

We are interested in a nonparametric version of their equation. To keep the specification reasonably
parsimonious yet flexible we use the following equation.

$$
    \begin{aligned}
    \text { avgverb } & =\beta _ {1}\left(\frac{\text { classize }}{40}\right)+\beta _ {2}\left(\frac{\text { classize }}{40}\right)^{2}+\beta _ {3}\left(\frac{\text { classize }}{40}\right)^{3} \cr
    & +\beta _ {4}\left(\frac{\text { disadvantaged }}{14}\right)+\beta _ {5}\left(\frac{\text { disadvantaged }}{14}\right)^{2}+\beta _ {6}\left(\frac{\text { disadvantaged }}{14}\right)^{3} \cr
    & +\beta _ {7}\left(\frac{\text { classize }}{40}\right)\left(\frac{\text { disadvantaged }}{14}\right)+\beta _ {8} \text { enrollment }+\beta _ {9} \text { grade } 4+\beta _ {10}+e .
    \end{aligned}
$$

This is a cubic equation in classize and disadvantaged, with a single interaction term, and linear in enrollment and grade4. The cubic in disadvantaged was selected by a delete-cluster cross-validation regression without classize. The cubic in classize was selected to allow for a minimal degree of nonparametric flexibility without overparameterization. The variables classize and disadvantaged were scaled by 40 and 14, respectively, so that the regression is well conditioned. The scaling for classize was selected so that the variable essentially falls in [0, 1] and the scaling for disadvantaged was selected so that its mean is 1.

Table 20.1: Nonparametric Instrumental Variable Regression for Reading Test Score

| &nbsp; | &nbsp; |
| :--- | :--- |
| classize/40 | 34.2 (33.4) |
| (classize/40) $^{2}$ | -61.2 (53.0) |
| (classize/40) ${ }^{3}$ | 29.0 (26.8) |
| disadvantaged/14 | -12.4 (1.7) |
| (disadvantaged/14) ${ }^{2}$ | 3.33 (0.54) |
| (disadvantaged/14) ${ }^{3}$ | -0.377 (0.078) |
| (classize/40)(disadvantaged/14) | 0.81 (1.77) |
| enrollment | 0.015 (0.007) |
| grade 4 | -1.96 (0.16) |
| Intercept | 77.0 (6.9) |

The equation is estimated by 2SLS using $(p / 40),(p / 40)^{2},(p / 40)^{3}$ and $(p / 40) \times($ disadvantaged $/ 14)$ as instruments for the four variables involving classize. The parameter estimates are reported in Table 20.1. The standard errors are clustered at the level of the school. Most of the individual coefficients do not have interpretable meaning, except the positive coefficient on enrollment shows that larger schools achieve slightly higher testscores, and the negative coefficient on grade4 shows that $4^{\text {th }}$ grade students have somewhat lower testscores than $5^{\text {th }}$ grade students.

To obtain a better interpretation of the results we display the estimated regression functions in Figure 20.8. Panel (a) displays the estimated effect of classize on reading test scores. Panel (b) displays the estimated effect of disadvantaged. In both figures the other variables are set at their sample means ${ }^{12}$.

*[Figure 20.8: image not reproduced; see manuscript p. 737.]*
Figure 20.8: Nonparametric Instrumental Variables Estimates of the Effect of Classize and Disadvantaged on Reading Test Scores

In panel (a) we can see that increasing class size decreases the average test score. This is consistent with the results from the linear model estimated by Angrist and Lavy (1999). The estimated effect is remarkably close to linear.

In panel (b) we can see that increasing the percentage of disadvantaged students greatly decreases the average test score. This effect is substantially greater in magnitude than the effect of classsize. The effect also appears to be nonlinear. The effect is precisely estimated with tight pointwise confidence bands.

We can also use the estimated model for hypothesis testing. The question addressed by Angrist and Lavy was whether or not classsize has an effect on test scores. Within the nonparametric model estimated here this hypothesis holds under the linear restriction $ℍ _ {0}: \beta _ {1}=\beta _ {2}=\beta _ {3}=\beta _ {7}=0$. Examining the individual coefficient estimates and standard errors it is unclear if this is a significant effect as none of these four coefficient estimates is statistically different from zero. This hypothesis is better tested by a Wald test (using cluster-robust variance estimates). This statistic is 12.7 which has an asymptotic p-value of 0.013. This suppports the hypothesis that class size has a negative effect on student performance.

We can also use the model to quantify the impact of class size on test scores. Consider the impact of increasing a class from 20 to 40 students. In the above model the predicted impact on test scores is

$$
    \theta=\frac{1}{2} \beta _ {1}+\frac{3}{4} \beta _ {2}+\frac{7}{8} \beta _ {3}+\frac{1}{2} \beta _ {4} .
$$

This is a linear function of the coefficients. The point estimate is $\widehat{\theta}=-2.96$ with a standard error of 1.21. (The point estimate is identical to the difference between the endpoints of the estimated function shown in panel (a).) This is a small but substantive impact.

**Note (printed slip).** Equation (20.42) for Maimonides' rule prints $p = \frac{\text{enrollment}}{1 + \lfloor 1 - \text{enrollment}/40 \rfloor}$, whose denominator vanishes for $\text{enrollment} \in (40, 80]$ (integer enrollments ${41, \ldots, 80}$) and is negative above ${80}$; read $p = \frac{\text{enrollment}}{1 + \lfloor (\text{enrollment} - 1)/40 \rfloor}$, matching the rule stated in the preceding sentence.

**Note (printed slip).** The predicted impact display for increasing class size from ${20}$ to ${40}$ students prints $\theta = \frac{1}{2} \beta _ 1 + \frac{3}{4} \beta _ 2 + \frac{7}{8} \beta _ 3 + \frac{1}{2} \beta _ 4$, using the disadvantaged main-effect coefficient $\beta _ 4$ instead of the interaction coefficient $\beta _ 7$ (evaluated at the unit mean of $\text{disadvantaged}/14$, $\frac{1}{2}\beta _ 1 + \frac{3}{4}\beta _ 2 + \frac{7}{8}\beta _ 3 + \frac{1}{2}\beta _ 7$ reproduces the reported point estimate $-2.96$).

**Note (addendum).** Mathematical completion: Three analytical checks confirm the reported series 2SLS results: (1) With $K = L = 10$ (${6}$ exogenous regressors plus ${4}$ endogenous terms `(classize/40)^j` for $j = 1, 2, 3$ and `(classize/40)(disadvantaged/14)` instrumented by the corresponding ${4}$ functions of $p/40$), the specification is **just-identified**, so series 2SLS coincides algebraically with indirect least squares $\widehat{\beta} _ {10} = (𝒁 _ {10}^{\prime}𝑿 _ {10})^{-1}𝒁 _ {10}^{\prime}𝒀$ (`Definition (20.26 NPIV model and series 2SLS estimator)`), where identification leverages the discontinuous Maimonides jumps of $p(\text{enr}) = \frac{\text{enr}}{1 + \lfloor(\text{enr} - 1)/40\rfloor}$ at $\text{enr} \in \lbrace41, 81, 121, \dots\rbrace$ conditional on smooth linear `enrollment`. (2) Under $ℍ _ {0} : \beta _ {1} = \beta _ {2} = \beta _ {3} = \beta _ {7} = 0$ ($q = 4$ linear restrictions), the school-clustered Wald statistic $W = 12.7$ is referred to $\chi _ {4}^{2}$, whose exact upper-tail probability is $ℙ[\chi _ {4}^{2} \ge 12.7] = (1 + 12.7/2)e^{-12.7/2} \approx 7.35 \times 0.0017467 \approx 0.01284$, matching the reported $p$-value ${0.013}$. (3) Increasing `classize` from ${20}$ ($c _ {1} = 1/2$) to ${40}$ ($c _ {2} = 1$) at the sample mean $\overline{\text{disadvantaged}/14} = 1$ gives $c _ {2} - c _ {1} = 1/2$, $c _ {2}^{2} - c _ {1}^{2} = 3/4$, $c _ {2}^{3} - c _ {1}^{3} = 7/8$, and corrected contrast $\theta = \frac{1}{2}\beta _ {1} + \frac{3}{4}\beta _ {2} + \frac{7}{8}\beta _ {3} + \frac{1}{2}\beta _ {7}$; plugging in the rounded Table 20.1 estimates ($\widehat{\beta} _ {1} = 34.2, \widehat{\beta} _ {2} = -61.2, \widehat{\beta} _ {3} = 29.0, \widehat{\beta} _ {7} = 0.81$) gives ${17.1} - 45.9 + 25.375 + 0.405 = -3.02$, agreeing with the unrounded estimate $\widehat{\theta} = -2.96$ ($\text{SE} = 1.21$, $t = -2.45$).

**Note.** Empirical NPIV application extending Angrist and Lavy (1999) on 4067 Israeli $4^{\text{th}}$ and $5^{\text{th}}$ grade classrooms (following Horowitz, 2011), estimating a cubic series specification in classize and disadvantaged by 2SLS with school-clustered standard errors (Table 20.1 and Figure 20.8). Section 20.30 Example: Angrist and Lavy (1999). Source passage: Ch_20/Ch_20.md, lines 1043-1102; manuscript p. 735-737.

**Note (references).** (1) Angrist, Joshua D. and Victor Lavy (1999): “Using Maimonides’ rule to estimate the effect of class size on scholastic achievement,” *Quarterly Journal of Economics*, 114, 533-575. · [DOI 10.1162/003355399556061](https://doi.org/10.1162/003355399556061) (2) Horowitz, Joel (2011): “Applied nonparametric instrumental variables estimation,” *Econometrica*, 79, 347-394. · [DOI 10.3982/ecta8662](https://doi.org/10.3982/ecta8662)
