<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch17.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 8 entries (8 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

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

---

### Example (17.3 centered wage window)

**Depends on:** Example (17.2 wage histograms)

**Statement.**
Continuing the wage density example from the previous section, suppose we want to estimate the density at $x={\char"24} 13$. Consider the histogram density estimate in Figure 17.1(a). It is based on the frequency of observations in the interval [10,20) which is a skewed window about $x=13$. It seems more sensible to center the window at $x=13$, for example to use [8,18) instead of [10,20). It also seems sensible to give more weight to observations close to $x=13$ and less to those at the edge of the window.

**Note.** Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 37-37; manuscript p. 337.

---

### Example (17.3 smoothed wage density)

**Depends on:** Example (17.2 wage histograms), Definition (17.3 kernel density estimator), Definition (17.3 common normalized kernels)

**Statement.**
To illustrate, Figure 17.3 displays the histogram estimator along with the kernel density estimator using the Gaussian kernel with the bandwidth $h=2.14$. (Bandwidth selection will be discussed in Section 17.9.) You can see that the density estimator is a smoothed version of the histogram. The density appears to be single-peaked, asymmetric, with its mode about $x={\char"24} 13$.

*[Figure 17.3: image not reproduced; see manuscript p. 340.]*
Figure 17.3: Kernel Density Estimator of Wage Density for Asian Women

**Note.** Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 101-104; manuscript p. 340.

---

### Example (17.4 bimodal smoothing bias)

**Depends on:** Theorem 17.1, Definition (17.3 common normalized kernels)

**Statement.**
To illustrate the bias of the kernel density estimator, Figure 17.4 displays the density

$$
    f(x)=\frac{3}{4} \phi(x-4)+\frac{1}{3} \phi\left(\frac{x-7}{3 / 4}\right)
$$

with the solid line. You can see that the density is bimodal, with local peaks at 4 and 7. Now imagine estimating this density using a Gaussian kernel and a bandwidth of $h=0.5$ (which turns out to be the reference rule (see Section 17.9) for a sample size $n=200$ ). The expectation $𝔼[\widehat{f}(x)]$ of this estimator is plotted using the long dashes. You can see that it has the same general shape with $f(x)$, with the same local peaks, but the peak and valley are attenuated. The expectation is a smoothed version of the actual density $f(x)$. The asymptotic approximation $f(x)+f^{\prime \prime}(x) h^{2} / 2$ is displayed using the short dashes. You can see that it is similar to the expecation $𝔼[\widehat{f}(x)]$, but is not identical. The difference between $f(x)$ and $𝔼[\widehat{f}(x)]$ is the bias of the estimator.

*[Figure 17.4: image not reproduced; see manuscript p. 343.]*
Figure 17.4: Smoothing Bias

**Note (addendum).** Mathematical completion: Because $\frac{4}{3}\phi\negthinspace\left(\frac{x - 7}{3/4}\right)$ is the $\mathrm{N}(7, (3/4)^2)$ density (`Definition 5.2`), $f(x) = \frac{3}{4}\phi(x - 4) + \frac{1}{4}\cdot\frac{4}{3}\phi\negthinspace\left(\frac{x - 7}{3/4}\right)$ is the two-component normal mixture $\frac{3}{4}\mathrm{N}(4, 1) + \frac{1}{4}\mathrm{N}(7, 9/16)$ integrating to $\frac{3}{4} + \frac{1}{4} = 1$. Convolving each normal component with the Gaussian kernel $h^{-1}\phi(u/h)$ ($\mathrm{N}(0, h^2){}$) via `Theorem 5.15` gives the exact finite-sample expectation $𝔼[\widehat{f}(x)] = \frac{3}{4\sqrt{1 + h^2}}\phi\negthinspace\left(\frac{x - 4}{\sqrt{1 + h^2}}\right) + \frac{1}{4\sqrt{9/16 + h^2}}\phi\negthinspace\left(\frac{x - 7}{\sqrt{9/16 + h^2}}\right)$ (component variances ${5}/4$ and ${13}/16$ at $h = 0.5$), whereas the asymptotic curve $f(x) + \frac{1}{2}f''(x)h^2$ uses $f''(x) = \frac{3}{4}((x - 4)^2 - 1)\phi(x - 4) + \frac{16}{27}\negthinspace\left(\frac{16}{9}(x - 7)^2 - 1\right)\negthinspace\phi\negthinspace\left(\frac{4(x - 7)}{3}\right)$ (justified for $K = \phi$ by the unbounded-support extension of `Theorem 17.1`). Moreover, the mixture mean is $\mu = \frac{3}{4}(4) + \frac{1}{4}(7) = \frac{19}{4}$, variance is $\sigma^2 = \frac{3}{4}(1 + 16) + \frac{1}{4}(\frac{9}{16} + 49) - (\frac{19}{4})^2 = \frac{165}{64}$ ($\sigma = \frac{\sqrt{165}}{8} \approx 1.6057$), and exact quartiles $q _ {0.25} \approx 3.5693$, $q _ {0.75} \approx 5.9394$ give $R/1.35 \approx 1.7557 \gt \sigma$ so $\widetilde{\sigma} = \min(\sigma, R/1.35) = \sigma$; thus at $n = 200$, $h = 0.5$ corresponds to Silverman's rule-of-thumb (17.17), $0.9\widetilde{\sigma}(200)^{-1/5} \approx 0.5008$, rather than (17.14), $1.06\sigma(200)^{-1/5} \approx 0.5899$.

**Note.** Here φ is the standard normal density, given in the Gaussian row of Table 17.1. Section 17.4 Bias of Density Estimator. Source passage: Ch_17/Ch_17.md, lines 185-191, 227-228; manuscript p. 342-343.

---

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

---

### Example (17.11 wage bandwidth comparison)

**Depends on:** Example (17.2 wage histograms), Definition (17.9 sample reference bandwidth rules), Procedure (17.10 Sheather-Jones bandwidth), Procedure (17.11 comparing candidate bandwidths)

**Statement.**
For example, take the empirical example presented at the beginning of this chapter, which are wages for the sub-sample of Asian women. There are $n=1149$ observations. Thus $n^{-1 / 5}=0.24$. The sample standard deviation is $s=20.6$. This means that the Gaussian optimal rule (17.15) is

$$
    h=s 1.06 n^{-1 / 5}=5.34 .
$$

The interquartile range is $\widehat{R}=18.8$. The robust estimate of standard deviation is $\widetilde{\sigma}=14.0$. The rule-of-thumb (17.17) is

$$
    h=0.9 s n^{-1 / 5}=3.08 .
$$

This is smaller than the Gaussian optimal bandwidth mostly because the robust standard deviation is much smaller than the sample standard deviation.

The Sheather-Jones bandwidth which solves (17.20) is $h=2.14$. This is significantly smaller than the other two bandwidths. This is because the empirical roughness estimate $\widehat{S} _ {2}$ is much larger than the normal reference value.

We estimate the density using these three bandwidths and the Gaussian kernel, and display the estimates in Figure 17.5. What we can see is that the estimate using the largest bandwidth (the Gaussian optimal) is the smoothest, and the estimate using the smallest bandwidth (Sheather-Jones) is the least smooth. The Gaussian optimal estimate understates the primary density mode, and overstates the left tail, relative to the other two. The Gaussian optimal estimate seems over-smoothed. The estimates using the rule-of-thumb and the Sheather-Jones bandwidth are reasonably similar, and the choice between the two may be made partly on aesthetics. The rule-of-thumb estimate produces a smoother estimate which may be more appealing to the eye, while the Sheather-Jones estimate produces more detail. My preference leans towards detail, and hence the Sheather-Jones bandwidth. This is the justification for the choice $h=2.14$ used for the density estimate which was displayed in Figure 17.3.

*[Figure 17.5: image not reproduced; see manuscript p. 349.]*
Figure 17.5: Choice of Bandwidth

**Referenced equations:**

$$
    h _ {r}=s 1.06 n^{-1 / 5} . \qquad (17.15)
$$

$$
    h _ {r}=0.9 \widetilde{\sigma} n^{-1 / 5} . \qquad (17.17)
$$

$$
    h=\left(\frac{R _ {K}}{\widehat{S} _ {2}\left(\widetilde{b} _ {2}(h)\right)}\right)^{1 / 5} n^{-1 / 5} . \qquad (17.20)
$$

**Note (printed slip).** The display giving 3.08 prints the sample standard deviation s. The stated bandwidth uses the robust scale 14.0 in (17.17).

**Note (addendum).** Mathematical completion: Verifying the reported numerical bandwidths at $n = 1149$: exact evaluation gives $1149^{-1/5} \approx 0.244307$ (rounded in the text to ${0.24}$), so with $s = 20.6$ the Gaussian reference rule (17.15) yields $20.6 \times 1.06 \times 1149^{-1/5} \approx 5.3347$ ($20.6 \times (4/3)^{1/5} \times 1149^{-1/5} \approx 5.3308$, reported as ${5.34}$ from unrounded sample $s$). With $\widehat{R} = 18.8$, `Definition (11.14 robust standard deviation estimator)` gives $\widehat{R}/1.34898 \approx 13.936$ ($\widehat{R}/1.35 \approx 13.926$, reported as $\widetilde{\sigma} = 14.0$). In the second display, $h = 0.9 s n^{-1/5} = 3.08$ contains a printed symbol slip ($s$ printed for $\widetilde{\sigma}$): $0.9 s n^{-1/5} \approx 4.529$, whereas evaluating (17.17) with $\widetilde{\sigma} = 14.0$ yields $0.9 \times 14.0 \times 1149^{-1/5} \approx 3.0783 \simeq 3.08$. Finally, solving (17.20) gives $h _ {\mathrm{SJ}} = 2.14 \lt 3.08 \lt 5.34$ because the strongly right-skewed CPS wage distribution has empirical second-derivative roughness $\widehat{S} _ 2(\widetilde{b} _ 2(2.14)) = \frac{(2\sqrt{\pi})^{-1}}{1149 \times 2.14^5} \approx 5.47 \times 10^{-6}$, which is ${13.9}$ times larger than the robust normal-reference roughness $\frac{3}{8\sqrt{\pi}}\widetilde{\sigma}^{-5} \approx 3.93 \times 10^{-7}$ and ${95.9}$ times larger than $\frac{3}{8\sqrt{\pi}}s^{-5} \approx 5.70 \times 10^{-8}$.

**Note.** Section 17.11 Recommendations for Bandwidth Selection. Source passage: Ch_17/Ch_17.md, lines 507-523, 527-528; manuscript p. 348-349.

---

### Example (17.11 wage kernel comparison)

**Depends on:** Example (17.11 wage bandwidth comparison), Definition (17.3 common normalized kernels), Procedure (17.10 Sheather-Jones bandwidth)

**Statement.**
We can also assess the impact of the choice of kernel function. In Figure 17.6 we display the density estimates calculated using the rectangular, Gaussian, and Epanechnikov kernel functions, and the Sheather-Jones bandwidth (optimized for the Gaussian kernel). The shapes of the three density estimates are very similar, and the Gaussian and Epanechnikov estimates are nearly indistinguishable, with the Gaussian slightly smoother. The estimate using the rectangular kernel, however, is noticably different. It is erratic and non-smooth. This illustrates how the rectangular kernel is a poor choice for density estimation, and the differences between the Gaussian and Epanechnikov kernels are typically minor.

*[Figure 17.6: image not reproduced; see manuscript p. 350.]*
Figure 17.6: Choice of Kernel

**Note (addendum).** Mathematical completion: Holding the Gaussian-optimized Sheather–Jones bandwidth $h = 2.14$ fixed across the Rectangular, Gaussian, and Epanechnikov kernels in Figure 17.6 is mathematically valid *only* because all three kernels in `Definition (17.3 common normalized kernels)` are normalized to unit variance ($\mu _ 2(K) = 1$, `Definition 17.2`): under (17.11), the kernel-dependent factor $R _ K^{1/5}$ equals $(2\sqrt{3})^{-1/5} \approx 0.7800$ (Rectangular), $(2\sqrt{\pi})^{-1/5} \approx 0.7764$ (Gaussian), and $(3\sqrt{5}/25)^{1/5} \approx 0.7687$ (Epanechnikov), differing by less than $1.5{\char"25}$ across all three kernels (whereas on the $[-1, 1]$ unnormalized scale of `Example (Section 17.13 Computation)`, holding $h$ fixed would mis-scale the smoothing windows by $\sqrt{3} \approx 1.732$ and $\sqrt{5} \approx 2.236$). The erratic jaggedness of the Rectangular curve is a regularity phenomenon rather than an AIMSE phenomenon: because $K _ {\mathrm{Rect}}(u) = (2\sqrt{3})^{-1}\mathbb{1}\lbrace\vert u\vert \lt \sqrt{3}\rbrace$ has jump discontinuities at $u = \pm\sqrt{3}$, $\widehat{f} _ {\mathrm{Rect}}(x)$ is a pure step function with up to ${2}n = 2298$ jump discontinuities of height $(2\sqrt{3}\thinspace nh)^{-1} \approx 0.000117$ at $x = X _ i \pm \sqrt{3}h$.

**Note.** The comparison uses the previous wage sample and holds its Gaussian-optimized Sheather-Jones bandwidth fixed. Section 17.11 Recommendations for Bandwidth Selection. Source passage: Ch_17/Ch_17.md, lines 530-533; manuscript p. 349-350.

---

### Example (Section 17.13 Computation)

**Depends on:** Definition (17.3 kernel density estimator), Definition (17.9 sample reference bandwidth rules), Procedure (17.10 Sheather-Jones bandwidth)

**Statement.**
In Stata, the kernel density estimator (17.2) can be computed and displayed using the `kdensity` command. By default it uses the Epanechnikov kernel and selects the bandwidth using the reference rule (17.17). One deficiency of the Stata `kdensity` command is that incorrectly implements the reference rule for kernels with non-unit variances. (This includes all kernel options in Stata other than the Epanechnikov and Gaussian). Consequently the `kdensity` command should only be used with either the Epanechnikov or Gaussian kernel.

R has several commands for density estimation, including the built-in command `density`. By default the latter uses the Gaussian kernel and the reference rule (17.17). The latter can be explicitly specified using the option `nrd0`. Other kernels and bandwidth selection methods are available, including (17.16) as the option `nrd` and the Sheather-Jones method as the option `SJ`.

MATLAB has the built-in function `kdensity`. By default it uses the Gaussian kernel and the reference rule (17.16).

**Referenced equations:**

$$
    \widehat{f}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) . \qquad (17.2)
$$

$$
    h _ {r}=0.9 \widetilde{\sigma} n^{-1 / 5} . \qquad (17.17)
$$

$$
    h _ {r}=\widetilde{\sigma} 1.06 n^{-1 / 5} . \qquad (17.16)
$$

**Note (printed slip).** The MATLAB paragraph prints kdensity for the built-in kernel density function ksdensity.

**Note (addendum).** Mathematical completion: By `Definition 17.2` and `Result (17.3 rescaling kernels and observations)`, if a software package parameterizes a symmetric kernel $K _ 0$ with non-unit variance $\sigma _ 0^2 = \int _ {-\infty}^\infty u^2 K _ 0(u)\thinspace du \ne 1$ (for instance, kernels supported on $[-1, 1]$ with $\sigma _ 0^2 = 1/3$ for Rectangular, $\sigma _ 0^2 = 1/5$ for standard $[-1, 1]$ Epanechnikov `epan2`, $\sigma _ 0^2 = 1/6$ for Triangular, or $\sigma _ 0^2 = 1/7$ for Biweight, whereas Stata's default `epanechnikov` is defined on $[-\sqrt{5}, \sqrt{5}]$ with $\sigma _ 0^2 = 1$), its normalized counterpart is $K(u) = \sigma _ 0 K _ 0(\sigma _ 0 u)$ with $R _ K = \sigma _ 0 R _ {K _ 0}$, and the equivalent bandwidth on $K _ 0$'s scale must divide by $\sigma _ 0$: $h _ 0(K _ 0) = \left(\frac{R _ {K _ 0}}{\sigma _ 0^4 R(f'')}\right)^{1/5}n^{-1/5} = \sigma _ 0^{-1} h _ 0(K)$ (for example, multiplying by $\sqrt{7} \approx 2.646$ for $[-1, 1]$ Biweight). Applying the unit-variance reference bandwidth $0.9\widetilde{\sigma} n^{-1/5}$ directly to $K _ 0$ without multiplying by $\sigma _ 0^{-1}$ (unlike R's `density`, which rescales all kernels to unit variance $\sigma _ 0^2 = 1$, and MATLAB's `ksdensity`) mis-scales the effective smoothing window by a factor of $\sigma _ 0$, severely under-smoothing whenever $\sigma _ 0 \lt 1$.

**Note.** Section 17.13 Computation. Source passage: Ch_17/Ch_17.md, lines 545-549; manuscript p. 351.
