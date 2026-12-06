[Econometrics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.18 CPS acceleration)

**Depends on:** Definition (10.18 accelerated bias-corrected percentile interval), Example (10.7 CPS bootstrap standard errors)

**Statement.**
The bootstrap $\mathrm{BC} _ {a}$ percentile intervals for the four estimators are reported in Table 13.2. They are generally similar to the BC intervals, though the intervals for $\sigma^{2}$ and $\mu$ are slightly shifted to the right.

In Stata, $\mathrm{BC} _ {a}$ intervals can be obtained by using the command `estat bootstrap, bca` or the command `estat bootstrap, all` after an estimation command which calculates standard errors via the bootstrap using the `bca` option.

**Note (printed slip).** The text prints “reported in Table 13.2”. The $\mathrm{BC} _ {a}$ percentile intervals are in Table 10.2.

**Note (addendum).** Mathematical completion: Computing Efron's jackknife acceleration $\widehat{a} = \frac{\sum _ {i=1}^{20}(\bar{\theta} - \widehat{\theta} _ {(-i)})^3}{6(\sum _ {i=1}^{20}(\bar{\theta} - \widehat{\theta} _ {(-i)})^2)^{3/2}}$ directly from the Table 10.1 leave-one-out columns yields $\widehat{a}(\beta _ 1) \approx -0.002$, $\widehat{a}(\beta _ 2) \approx +0.003$, $\widehat{a}(\sigma^2) \approx +0.063$, and $\widehat{a}(\mu) \approx +0.032$: positive $\widehat{a}$ for $\sigma^2$ and $\mu$ reflects right-skewed sampling distributions whose variance grows with the parameter, shifting both $x(0.025)$ and $x(0.975)$ upward (since $\frac{\partial}{\partial a}\negthinspace\left(\frac{w}{1 - a w}\right) = \frac{w^2}{(1 - a w)^2} \gt 0$ for every $w = z _ \beta + z _ 0 \neq 0$!) and moving the $\mathrm{BC} _ a$ interval rightward relative to BC (visible beyond Table 10.2's two-digit rounding).

**Note.** Section 10.18 $\mathrm{BC} _ {a}$ Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 1015-1017; manuscript p. 283.
