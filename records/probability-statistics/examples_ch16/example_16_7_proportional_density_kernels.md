[Probability and Statistics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.7 proportional density kernels)

**Depends on:** Definition (16.7 proportionality to a density)

**Statement.**
For example,

1. $g(p)=p^{x}(1-p)^{y}$ is proportional to the beta(${1}+x, 1+y$) density.
2. $g(\theta)=\theta^{a} \exp (-\theta b)$ is proportional to the gamma $(1+a, b)$ density.
3. $g(\mu)=\exp \left(-a(\mu-b)^{2}\right)$ is proportional to the $\mathrm{N}(b, 1 / 2 a)$ density.

**Note (addendum).** Mathematical completion: Each kernel proportionality holds if and only if the support and integrability bounds below are satisfied (outside which the integral diverges and no proper probability density exists): (1) $p \in (0, 1)$ with $x \gt -1$ and $y \gt -1$, so $1 + x \gt 0$, $1 + y \gt 0$, and $\int _ {0}^{1} p^{x}(1 - p)^{y}\thinspace dp = B(1 + x, 1 + y) \in (0, \infty)$ (`Definition (3.20 beta distribution and beta function)`); (2) $\theta \in (0, \infty)$ with $a \gt -1$ and $b \gt 0$, so $1 + a \gt 0$ and $\int _ {0}^{\infty} \theta^{a}e^{-b\theta}\thinspace d\theta = \Gamma(1 + a)/b^{1 + a} \in (0, \infty)$ (`Definition (3.17 gamma distribution)`, `Theorem A.28`); and (3) $\mu \in ℝ$ with $b \in ℝ$ and $a \gt 0$, so variance $(2a)^{-1} \gt 0$ and $\int _ {-\infty}^{\infty} e^{-a(\mu - b)^{2}}\thinspace d\mu = \sqrt{\pi/a} \in (0, \infty)$ (`Theorem A.27`).

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 198-202; manuscript p. 321.
