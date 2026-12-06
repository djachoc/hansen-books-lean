[Probability and Statistics: records](../README.md) / [`examples_ch17`](README.md)

### Example (17.2 wage histograms)

**Depends on:** Definition (17.2 histogram density estimator)

**Statement.**
To make things concrete, we again use the March 2009 Current Population Survey, but in this application use the subsample of Asian women which has $n=1149$ observations. Our goal is to estimate the density $f(x)$ of hourly wages for this group.

To illustrate, Figure 17.1(a) displays the histogram of the sample described above, using bins of width &#8203;\$10. For example, the first bar shows that 189 of the 1149 individuals had wages in the range [0,10) so the height of the histogram is $189 /(1149 \times 10)=0.016$.

The histogram in Figure 17.1(a) is a rather crude estimate. For example, it in uninformative whether &#8203;\$11 or &#8203;\$19 wages are more prevalent. To address this we display in Figure 17.1(b) a histogram calculated with bins of width &#8203;\$1. In contrast with part (a) this appears quite noisy, and we might guess that the peaks and valleys are sampling noise. We would like an estimator which avoids the two extremes shown in Figures 17.1. For this we consider smoother estimators in the following section.

*[Figure 17.1: image not reproduced; see manuscript p. 337.]*
(a) Bin Width = 10    (b) Bin Width = 1

Figure 17.1: Histogram Estimate of Wage Density for Asian Women

**Note (addendum).** Mathematical completion: For the first bin $I _ 1 = [0, 10)$ with $n = 1149$, $w = 10$, and $n _ 1 = 189$, the exact histogram height in (17.1) is $\frac{189}{1149 \times 10} = \frac{63}{3830} \approx 0.016449$, rounded in the text to ${0.016}$. Mathematically, the visual contrast between $w = 10$ (oversmoothed) and $w = 1$ (undersmoothed) reflects the histogram bias-variance trade-off: for $f \in C^1$ on $I _ j = [x _ {j-1}, x _ j)$ with midpoint $x _ j^{\mathrm{mid}} = x _ {j-1} + w/2$, Taylor expansion (`Theorem A.16`) gives $\mathop{\mathrm{bias}}\nolimits[\widehat{f}(x)] = \frac{1}{w}\int _ {I _ j}(f(v) - f(x))\thinspace dv = (x _ j^{\mathrm{mid}} - x)f'(x) + O(w^2) = O(w)$ (first-order linear bias away from bin midpoints) and $\mathop{\mathrm{var}}\nolimits[\widehat{f}(x)] = \frac{f(x)}{nw} + O(n^{-1})$; integrating over $ℝ$ yields $\mathop{\mathrm{IMSE}}\nolimits _ {\mathrm{hist}}(w) = \frac{1}{12}w^2\int _ {-\infty}^\infty (f'(x))^2\thinspace dx + \frac{1}{nw} + o(w^2 + (nw)^{-1})$, whose optimal bin width $w _ 0 = \bigl(6 / \int _ {-\infty}^\infty (f'(x))^2\thinspace dx\bigr)^{1/3} n^{-1/3}$ achieves only $\mathop{\mathrm{IMSE}}\nolimits _ {\mathrm{hist}}(w _ 0) \asymp n^{-2/3}$ (Scott (1979); Silverman (1986, Section 3.2)), strictly slower than the $O(n^{-4/5})$ rate achieved by centered symmetric kernel smoothing in `Theorem 17.3`.

**Note.** Section 17.2 Histogram Density Estimation. Source passage: Ch_17/Ch_17.md, lines 16-16, 26-33; manuscript p. 336-337.

**Note (references).** (1) Scott, David W. (1979): “On optimal and data-based histograms,” *Biometrika*, 66, 605-610. · [DOI 10.1093/biomet/66.3.605](https://doi.org/10.1093/biomet/66.3.605) (2) Silverman, Bernard W. (1986): *Density Estimation for Statistics and Data Analysis*. London: Chapman and Hall. · [Digital reprint DOI 10.1201/9781315140919](https://doi.org/10.1201/9781315140919) · [Print ISBN 0-412-24620-1](https://openlibrary.org/isbn/0412246201)
