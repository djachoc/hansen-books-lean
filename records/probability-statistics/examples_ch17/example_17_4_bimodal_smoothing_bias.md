[Probability and Statistics: records](../README.md) / [`examples_ch17`](README.md)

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
