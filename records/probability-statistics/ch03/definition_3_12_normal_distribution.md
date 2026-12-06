[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.12 normal distribution)

**Depends on:** none

**Statement.**
A **Normal** random variable, typically written $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$, has density

$$
    \begin{aligned}
    f\left(x \mid \mu, \sigma^{2}\right) & =\frac{1}{\sqrt{2 \pi \sigma^{2}}} \exp \left(-\frac{(x-\mu)^{2}}{2 \sigma^{2}}\right), \quad x \in ℝ \cr
    \mu & \in ℝ \cr
    \sigma^{2} & \gt0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Setting $\sigma = +\sqrt{\sigma^{2}} \gt 0$ and substituting $z = (x - \mu)/\sigma$ ($dx = \sigma\thinspace dz$) reduces normalization to the standard Gaussian integral (`ProbabilityTheory.gaussianReal` in `Mathlib`; Theorem 5.1 and Theorem 5.2; companion `hansen_2022_econometrics :: Definition (5.2 standard normal distribution)` and `hansen_2022_econometrics :: Definition (5.2 univariate normal distribution)`): using evenness and substituting $t = z^{2}/2$ ($dz = (2t)^{-1/2}\thinspace dt$) on $(0, \infty)$ with Theorem A.27 / part 5 of Theorem A.28 ($\Gamma(1/2) = \sqrt{\pi}$) gives $\int _ {-\infty}^{\infty} f(x \mid \mu, \sigma^{2})\thinspace dx = \frac{2}{\sqrt{2\pi}}\int _ {0}^{\infty} e^{-z^{2}/2}\thinspace dz = \frac{1}{\sqrt{\pi}}\int _ {0}^{\infty} t^{-1/2}e^{-t}\thinspace dt = \frac{\Gamma(1/2)}{\sqrt{\pi}} = 1$ (while as $\sigma^{2} \downarrow 0$, $\mathrm{N}(\mu, \sigma^{2})$ converges weakly to the degenerate point mass $\delta _ {\mu}$).

**Note.** Section 3.12 Normal Distribution. Source passage: Ch_03/Ch_03.md, lines 262-270; manuscript p. 61.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
