[Probability and Statistics: records](../README.md) / [`examples_ch17`](README.md)

### Example (17.8 Gaussian kernel efficiency)

**Depends on:** Theorem 17.3, Definition (17.7 asymptotic integrated mean squared error), Definition (17.3 common normalized kernels), Theorem 17.4

**Statement.**
It is also interesting to calculate the efficiency loss obtained by using a different kernel. Inserting the optimal bandwidth (17.11) into the AIMSE (17.10) and a little algebra we find that for any kernel the optimal AIMSE is

$$
    \mathop{\mathrm{AIMSE}}\nolimits _ {0}(K)=\frac{5}{4} R\left(f^{\prime \prime}\right)^{1 / 5} R _ {K}^{4 / 5} n^{-4 / 5} .
$$

The square root of the ratio of the optimal AIMSE of the Gaussian kernel to the Epanechnikov kernel is

$$
    \left(\frac{\mathrm{AIMSE} _ {0}(\text { Gaussian })}{\mathrm{AIMSE} _ {0}(\text { Epanechnikov })}\right)^{1 / 2}=\left(\frac{R _ {K}(\text { Gaussian })}{R _ {K}(\text { Epanechnikov })}\right)^{2 / 5}=\left(\frac{1 / 2 \sqrt{\pi}}{3 \sqrt{5} / 25}\right)^{2 / 5} \simeq 1.02 .
$$

Thus the efficiency loss ${ }^{1}$ from using the Gaussian kernel relative to the Epanechnikov is only 2\%. This is not particularly large. Therefore from an efficiency viewpoint the Epanechnikov is optimal, and the Gaussian is near-optimal.

The Gaussian kernel has other advantages over the Epanechnikov. The Gaussian kernel possesses derivatives of all orders (is infinitely smooth) so kernel density estimates with the Gaussian kernel will also have derivatives of all orders. This is not the case with the Epanechnikov kernel, as its first derivative is discontinuous at the boundary of its support. Consequently, estimates calculated using the Gaussian kernel are smoother and particularly well suited for estimation of density derivatives. Another useful feature is that the density estimator $\widehat{f}(x)$ with the Gaussian kernel is non-zero for all $x$, which can be a useful feature if the inverse $\widehat{f}(x)^{-1}$ is desired. These considerations lead to the practical recommendation to use the Gaussian kernel. A compromise is the Biweight kernel, which has nearly the efficiency of the Epanechnikov, yet is fourth-order differentiable, so is useful for estimation of low-order density derivatives.

${ }^{1}$ Measured by root AIMSE.

**Referenced equations:**

$$
    h _ {0}=\left(\frac{R _ {K}}{R\left(f^{\prime \prime}\right)}\right)^{1 / 5} n^{-1 / 5} . \qquad (17.11)
$$

$$
    \text { AIMSE }=\frac{1}{4} R\left(f^{\prime \prime}\right) h^{4}+\frac{R _ {K}}{n h} \qquad (17.10)
$$

**Note (addendum).** The closing paragraph calls the Biweight kernel fourth-order differentiable. Its quartic piece joins zero with a continuous first derivative, but the second derivative has a jump at either endpoint of its support.

**Note (addendum).** Mathematical completion: Assuming $0 \lt R(f'') \lt \infty$ and a normalized kernel ($\mu _ 2(K) = 1$), substituting $h _ 0 = (R _ K / R(f''))^{1/5}n^{-1/5}$ from (17.11) into (17.10) gives integrated squared bias $\frac{1}{4}R(f'')h _ 0^4 = \frac{1}{4}R(f'')^{1/5}R _ K^{4/5}n^{-4/5}$ and integrated variance $\frac{R _ K}{n h _ 0} = R(f'')^{1/5}R _ K^{4/5}n^{-4/5}$ (an exact ${1}:4$ squared-bias-to-variance ratio at $h _ 0$), whose sum is $\mathop{\mathrm{AIMSE}}\nolimits _ 0(K) = \frac{5}{4}R(f'')^{1/5}R _ K^{4/5}n^{-4/5}$ (for an unnormalized second-order kernel $K _ 0$, $R _ K^{4/5}$ is replaced by the scale-invariant canonical factor $(\mu _ 2(K _ 0)^2 R _ {K _ 0}^4)^{1/5}$; Silverman (1986, Section 3.3.2)). The exact root-AIMSE ratios $(R _ K / R _ {K _ \ast})^{2/5}$ relative to the Epanechnikov kernel ($R _ {K _ \ast} = 3\sqrt{5}/25$) are $\left(\frac{25}{6\sqrt{5\pi}}\right)^{2/5} \approx 1.02021$ for Gaussian ($R _ \phi = (2\sqrt{\pi})^{-1}$), $\left(\frac{125\sqrt{7}}{147\sqrt{5}}\right)^{2/5} \approx 1.00245$ for Biweight, $\left(\frac{25\sqrt{6}}{27\sqrt{5}}\right)^{2/5} \approx 1.00570$ for Triangular, and $\left(\frac{25}{6\sqrt{15}}\right)^{2/5} \approx 1.02967$ for Rectangular. Because $\widehat{f}(x) = (nh)^{-1}\sum _ {i=1}^n K((X _ i - x)/h)$ is a finite positive linear combination of shifted dilations of $K$, $\widehat{f}$ belongs to $C^k(ℝ)$ globally whenever $K \in C^k(ℝ)$ ($k = \infty$ with $\widehat{f}(x) \gt 0$ for all $x \in ℝ$ when $K = \phi$, $k = 0$ and Lipschitz when $K$ is Epanechnikov, and $k = 1$—not $C^4(ℝ)$—with piecewise-quadratic step-discontinuous $\widehat{f}''$ jumping at $X _ i \pm \sqrt{7}h$ when $K$ is Biweight).

**Note.** Footnote 1 specifies that efficiency loss is measured by root AIMSE. Section 17.8 Optimal Kernel. Source passage: Ch_17/Ch_17.md, lines 308-322, 750-750; manuscript p. 345.

**Note (references).** (1) Silverman, Bernard W. (1986): *Density Estimation for Statistics and Data Analysis*. London: Chapman and Hall. · [Digital reprint DOI 10.1201/9781315140919](https://doi.org/10.1201/9781315140919) · [Print ISBN 0-412-24620-1](https://openlibrary.org/isbn/0412246201)
