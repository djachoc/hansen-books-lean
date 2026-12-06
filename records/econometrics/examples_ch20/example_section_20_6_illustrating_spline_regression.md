[Econometrics: records](../README.md) / [`examples_ch20`](README.md)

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
