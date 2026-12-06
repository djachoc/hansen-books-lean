<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch16.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 15 entries (15 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (16.2 normal marginal density)

**Depends on:** Definition (16.2 marginal density), Theorem 5.17

**Statement.**
As an example, suppose a model is $X \sim \mathrm{\nobreakspace N}(\theta, 1)$ with prior $\theta \sim \mathrm{N}(0,1)$. From Theorem 5.17 we can calculate that the joint distribution of $(X, \theta)$ is bivariate normal with mean vector $(0,0)^{\prime}$ and covariance matrix

$$
    \left[\begin{array}{ll}2 & 1 \cr 1 & 1\end{array}\right] .
$$

The marginal density of $X$ is $X \sim \mathrm{\nobreakspace N}(0,2)$.

**Note (addendum).** Mathematical completion: Here $X \sim \mathrm{N}(\theta, 1)$ denotes the conditional distribution $X \mid \theta \sim \mathrm{N}(\theta, 1)$. Applying `Theorem 5.17` with $(Y, X _ {\mathrm{Thm\thinspace5.17}}) = (X, \theta)$, prior mean $\mu = 0$, prior variance $\Sigma _ {XX} = 1$, and conditional variance $\Sigma _ {YY} = 1$ gives joint mean $(0, 0)^{\prime}$ and joint covariance

$$
    \begin{bmatrix} \Sigma _ {YY} + \Sigma _ {XX} & \Sigma _ {XX} \cr \Sigma _ {XX} & \Sigma _ {XX} \end{bmatrix} = \begin{bmatrix} 2 & 1 \cr 1 & 1 \end{bmatrix} \gt 0 ,
$$

whose first coordinate has marginal distribution $X \sim \mathrm{N}(0, 2)$; equivalently, completing the square $(x - \theta)^{2} + \theta^{2} = 2(\theta - x/2)^{2} + x^{2}/2$ in `Definition (16.2 marginal density)` yields $m(x) = \int _ {-\infty}^{\infty} \frac{1}{2\pi}e^{-(\theta - x/2)^{2}}e^{-x^{2}/4}\thinspace d\theta = \frac{1}{\sqrt{4\pi}}e^{-x^{2}/4}$ via `Theorem A.27`.

**Note.** Section 16.2 Bayesian Probability Model. Source passage: Ch_16/Ch_16.md, lines 40-40; manuscript p. 317.

---

### Example (16.3 normal posterior density)

**Depends on:** Example (16.2 normal marginal density), Definition (16.3 posterior density), Theorem 5.17

**Statement.**
Take our earlier example where $X \sim \mathrm{\nobreakspace N}(\theta, 1)$ and $\theta \sim \mathrm{N}(0,1)$. We can calculate from Theorem 5.17 that the posterior density is $\theta \sim \mathrm{N}\left(\frac{X}{2}, \frac{1}{2}\right)$.

**Note (addendum).** Mathematical completion: The notation $\theta \sim \mathrm{N}(X/2, 1/2)$ denotes the conditional posterior distribution $\theta \mid X \sim \mathrm{N}(X/2, 1/2)$. In `Theorem 5.17` with $(Y, X _ {\mathrm{Thm\thinspace5.17}}) = (X, \theta)$, $\mu = 0$, $\Sigma _ {XX} = 1$, and $\Sigma _ {YY} = 1$ (so $\Sigma _ {YY} + \Sigma _ {XX} = 2 \gt 0$ is invertible), the conditional mean is $\Sigma _ {YY}(\Sigma _ {YY} + \Sigma _ {XX})^{-1}\mu + \Sigma _ {XX}(\Sigma _ {YY} + \Sigma _ {XX})^{-1}X = \frac{1}{2}(0) + \frac{1}{2}X = \frac{X}{2}$ and the conditional variance is $\Sigma _ {XX} - \Sigma _ {XX}(\Sigma _ {YY} + \Sigma _ {XX})^{-1}\Sigma _ {XX} = 1 - \frac{1}{2} = \frac{1}{2}$ (matching the precision update ${1} + 1 = 2$ of `Result (16.9 mean with known precision)` with $n = \nu = \bar{\nu} = 1$ and $\bar{\mu} = 0$).

**Note.** Section 16.3 Posterior Density. Source passage: Ch_16/Ch_16.md, lines 82-82; manuscript p. 318.

---

### Example (16.4 absolute loss)

**Depends on:** Definition (16.4 Bayes Risk), Definition (16.3 posterior density)

**Statement.**
As another example, for scalar $\theta$ consider absolute loss $\ell(T, \theta)=\vert T-\theta\vert$. In this case the Bayes Risk is

$$
    R(T \mid X)=\int _ {\Theta}\vert T-\theta\vert \pi(\theta \mid X) d \theta.
$$

which is minimized by

$$
    \widetilde{\theta} _ {\text {Bayes }}=\mathop{\mathrm{median}}\nolimits(\theta \mid X),
$$

the median of the posterior density. Thus the posterior median is the Bayes estimator under absolute loss.

**Note (addendum).** Mathematical completion (omitted proof of posterior median and check-loss quantile optimality): Let $\Pi(\cdot \mid X)$ be any proper posterior probability distribution on $ℝ$ (discrete, continuous, or mixed, not requiring a Lebesgue density) with finite posterior first moment $𝔼[\vert\theta\vert \mid X] \lt \infty$ (without which $\vert T - \theta\vert \ge \vert\theta\vert - \vert T\vert$ yields $R(T \mid X) = +\infty$ for all $T \in ℝ$, as under a Cauchy $t _ {1}$ posterior). More generally, fix any quantile level $\tau \in (0, 1)$ and consider the asymmetric check (pinball) loss $\ell _ {\tau}(T, \theta) = \rho _ {\tau}(\theta - T) := (\theta - T)(\tau - \mathbb{1}\lbrace\theta \lt T\rbrace)$ of companion `hansen_2022_econometrics :: Definition (24.4 check function)`, noting that $\tau = 1/2$ recovers absolute loss $\vert T - \theta\vert = 2\rho _ {1/2}(\theta - T)$. Since $0 \le \rho _ {\tau}(\theta - T) \le \max(\tau, 1 - \tau)(\vert\theta\vert + \vert T\vert) \in L^{1}(\Pi(\cdot \mid X))$, $R _ {\tau}(T \mid X) := 𝔼[\rho _ {\tau}(\theta - T) \mid X] \lt \infty$ for all $T \in ℝ$. Let $q \in ℝ$ be any posterior $\tau$-quantile (`Definition (2.9 quantiles and percentiles)`), characterized by $ℙ[\theta \le q \mid X] \ge \tau$ and $ℙ[\theta \ge q \mid X] \ge 1 - \tau$ (equivalently $ℙ[\theta \lt q \mid X] \le \tau$; for instance $q = \inf\lbrace t \in ℝ : ℙ[\theta \le t \mid X] \ge \tau\rbrace$). For any $T \gt q$, checking the three exhaustive regions $\theta \le q$, $q \lt \theta \le T$, and $\theta \gt T$ establishes the exact algebraic identity $\rho _ {\tau}(\theta - T) - \rho _ {\tau}(\theta - q) = (T - q)(\mathbb{1}\lbrace\theta \le q\rbrace - \tau) + (T - \theta)\mathbb{1}\lbrace q \lt \theta \le T\rbrace$; taking conditional expectations given $X$ (Bass (2024, Theorem 7.4)) yields $R _ {\tau}(T \mid X) - R _ {\tau}(q \mid X) = (T - q)(ℙ[\theta \le q \mid X] - \tau) + 𝔼[(T - \theta)\mathbb{1}\lbrace q \lt \theta \le T\rbrace \mid X] \ge 0$. Symmetrically, for any $T \lt q$, $\rho _ {\tau}(\theta - T) - \rho _ {\tau}(\theta - q) = (q - T)(\tau - \mathbb{1}\lbrace\theta \lt q\rbrace) + (\theta - T)\mathbb{1}\lbrace T \le \theta \lt q\rbrace$ yields $R _ {\tau}(T \mid X) - R _ {\tau}(q \mid X) = (q - T)(\tau - ℙ[\theta \lt q \mid X]) + 𝔼[(\theta - T)\mathbb{1}\lbrace T \le \theta \lt q\rbrace \mid X] \ge 0$ (companion `hansen_2022_econometrics :: Theorem 24.2`; van der Vaart (1998, Example 5.4); Koenker (2005, Section 1.3)). Thus the set of minimizers of $R _ {\tau}(T \mid X)$ is precisely the closed interval $[q^{-}(\tau \mid X), q^{+}(\tau \mid X)]$ of posterior $\tau$-quantiles (a unique singleton whenever $t \mapsto ℙ[\theta \le t \mid X]$ is strictly increasing across $\tau$, e.g. $\pi(\cdot \mid X) \gt 0$ near $q$); setting $\tau = 1/2$ and multiplying by ${2}$ proves that every posterior median minimizes $R(T \mid X) = 𝔼[\vert T - \theta\vert \mid X]$, and if $𝔼 _ {\pi}[\vert\theta\vert] \lt \infty$ under a proper prior, Fubini-Tonelli (Bass (2024, Theorem 11.3)) implies $q(\tau \mid X)$ minimizes integrated Bayes check/absolute risk $r(\pi, T)$.

**Note.** Section 16.4 Bayesian Estimation. Source passage: Ch_16/Ch_16.md, lines 124-136; manuscript p. 319.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Koenker, Roger (2005): *Quantile Regression*, Cambridge University Press. · [DOI 10.1017/cbo9780511754098](https://doi.org/10.1017/cbo9780511754098) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (16.5 normal prior spread)

**Depends on:** Definition (16.5 parametric prior)

**Statement.**
Take the mean $\mu$ from a normal distribution and consider the prior $\mathrm{N}(\bar{\mu}, v)$. The prior is centered at $\bar{\mu}$ and the spread is controlled by $v$. These control the shape of the prior.

**Note (addendum).** Mathematical completion: Requires $\bar{\mu} \in ℝ$ and strictly positive prior variance $v \gt 0$ so that $\mathrm{N}(\bar{\mu}, v)$ admits a nondegenerate proper Lebesgue density $(2\pi v)^{-1/2}\exp(-(x - \bar{\mu})^{2}/(2v))$ on $ℝ$ (whereas $v = 0$ collapses to the atomic point-mass Dirac prior $\delta _ {\bar{\mu}}$ imposing the dogmatic restriction $\mu = \bar{\mu}$).

**Note.** Section 16.5 Parametric Priors. Source passage: Ch_16/Ch_16.md, lines 151-151; manuscript p. 320.

---

### Example (16.7 proportional density kernels)

**Depends on:** Definition (16.7 proportionality to a density)

**Statement.**
For example,

1. $g(p)=p^{x}(1-p)^{y}$ is proportional to the beta(${1}+x, 1+y$) density.
2. $g(\theta)=\theta^{a} \exp (-\theta b)$ is proportional to the gamma $(1+a, b)$ density.
3. $g(\mu)=\exp \left(-a(\mu-b)^{2}\right)$ is proportional to the $\mathrm{N}(b, 1 / 2 a)$ density.

**Note (addendum).** Mathematical completion: Each kernel proportionality holds if and only if the support and integrability bounds below are satisfied (outside which the integral diverges and no proper probability density exists): (1) $p \in (0, 1)$ with $x \gt -1$ and $y \gt -1$, so $1 + x \gt 0$, $1 + y \gt 0$, and $\int _ {0}^{1} p^{x}(1 - p)^{y}\thinspace dp = B(1 + x, 1 + y) \in (0, \infty)$ (`Definition (3.20 beta distribution and beta function)`); (2) $\theta \in (0, \infty)$ with $a \gt -1$ and $b \gt 0$, so $1 + a \gt 0$ and $\int _ {0}^{\infty} \theta^{a}e^{-b\theta}\thinspace d\theta = \Gamma(1 + a)/b^{1 + a} \in (0, \infty)$ (`Definition (3.17 gamma distribution)`, `Theorem A.28`); and (3) $\mu \in ℝ$ with $b \in ℝ$ and $a \gt 0$, so variance $(2a)^{-1} \gt 0$ and $\int _ {-\infty}^{\infty} e^{-a(\mu - b)^{2}}\thinspace d\mu = \sqrt{\pi/a} \in (0, \infty)$ (`Theorem A.27`).

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 198-202; manuscript p. 321.

---

### Example (16.7 Beta)

**Depends on:** Definition (16.7 proportionality to a density)

**Statement.**
**Example**: Beta

$$
    \begin{aligned}
    \mathop{\mathrm{beta}}\nolimits\left(\alpha _ {1}, \beta _ {1}\right) \times \mathop{\mathrm{beta}}\nolimits\left(\alpha _ {2}, \beta _ {2}\right) & \propto x^{\alpha _ {1}-1}(1-x)^{\beta _ {1}-1} x^{\alpha _ {2}-1}(1-x)^{\beta _ {2}-1} \cr
    & =x^{\alpha _ {1}+\alpha _ {2}-1}(1-x)^{\beta _ {1}+\beta _ {2}-1} \cr
    & \propto \mathop{\mathrm{beta}}\nolimits\left(\alpha _ {1}+\alpha _ {2}, \beta _ {1}+\beta _ {2}\right) .
    \end{aligned}
$$

**Note (addendum).** The second row gives the exponents $\alpha _ 1+\alpha _ 2-1$ and $\beta _ 1+\beta _ 2-1$. Adding the exponents in the first row gives each sum minus two, so the beta parameters in the last row are each one too large.

**Note (addendum).** Mathematical completion: Note a printed exponent typo in the first inline equation (`Note (printed slip)`): multiplying $x^{\alpha _ {1}-1}(1-x)^{\beta _ {1}-1}$ by $x^{\alpha _ {2}-1}(1-x)^{\beta _ {2}-1}$ gives $x^{\alpha _ {1}+\alpha _ {2}-2}(1-x)^{\beta _ {1}+\beta _ {2}-2} = x^{(\alpha _ {1}+\alpha _ {2}-1)-1}(1-x)^{(\beta _ {1}+\beta _ {2}-1)-1}$ (not $-1$). For proper $\mathop{\mathrm{beta}}\nolimits(\alpha _ {i}, \beta _ {i})$ densities ($\alpha _ {i} \gt 0, \beta _ {i} \gt 0$, $i = 1, 2$) on $x \in (0, 1)$, this product kernel is integrable on $(0, 1)$ and proportional to $\mathop{\mathrm{beta}}\nolimits(\alpha _ {1} + \alpha _ {2} - 1, \beta _ {1} + \beta _ {2} - 1)$ if and only if $\alpha _ {1} + \alpha _ {2} \gt 1$ and $\beta _ {1} + \beta _ {2} \gt 1$, with normalizing constant $B(\alpha _ {1} + \alpha _ {2} - 1, \beta _ {1} + \beta _ {2} - 1)/[B(\alpha _ {1}, \beta _ {1})B(\alpha _ {2}, \beta _ {2})]$ (for example, when $\alpha _ {1} = \alpha _ {2} = 1/2$ and $\beta _ {1} = \beta _ {2} = 1$, the product equals $\pi^{-2}x^{-1}$, whose integral over $(0, 1)$ is $+\infty$).

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 220-228; manuscript p. 321.

---

### Example (16.7 Gamma)

**Depends on:** Definition (16.7 proportionality to a density)

**Statement.**
**Example**: Gamma

$$
    \begin{aligned}
    \mathop{\mathrm{gamma}}\nolimits\left(\alpha _ {1}, \beta _ {1}\right) \times \mathop{\mathrm{gamma}}\nolimits\left(\alpha _ {2}, \beta _ {2}\right) & \propto x^{\alpha _ {1}-1} \exp \left(-x \beta _ {1}\right) x^{\alpha _ {2}-1} \exp \left(-x \beta _ {2}\right) \cr
    & =x^{\alpha _ {1}+\alpha _ {2}-2} \exp \left(-x\left(\beta _ {1}+\beta _ {2}\right)\right) \cr
    & \propto \mathop{\mathrm{gamma}}\nolimits\left(\alpha _ {1}+\alpha _ {2}-1, \beta _ {1}+\beta _ {2}\right)
    \end{aligned}
$$

if $\alpha _ {1}+\alpha _ {2}\gt1$.

**Note (addendum).** Mathematical completion: Requires $\alpha _ {1}, \alpha _ {2}, \beta _ {1}, \beta _ {2} \gt 0$ on support $x \in (0, \infty)$; then $\beta _ {1} + \beta _ {2} \gt 0$ holds automatically, and $\alpha _ {1} + \alpha _ {2} \gt 1$ is necessary and sufficient for $\int _ {0}^{\infty} x^{\alpha _ {1}+\alpha _ {2}-2}e^{-(\beta _ {1}+\beta _ {2})x}\thinspace dx = \Gamma(\alpha _ {1} + \alpha _ {2} - 1)/(\beta _ {1} + \beta _ {2})^{\alpha _ {1} + \alpha _ {2} - 1} \lt \infty$ (`Theorem A.28`), with exact product identity $\mathop{\mathrm{gamma}}\nolimits(\alpha _ {1}, \beta _ {1})\mathop{\mathrm{gamma}}\nolimits(\alpha _ {2}, \beta _ {2}) = \frac{\beta _ {1}^{\alpha _ {1}}\beta _ {2}^{\alpha _ {2}}\Gamma(\alpha _ {1}+\alpha _ {2}-1)}{\Gamma(\alpha _ {1})\Gamma(\alpha _ {2})(\beta _ {1}+\beta _ {2})^{\alpha _ {1}+\alpha _ {2}-1}}\mathop{\mathrm{gamma}}\nolimits(\alpha _ {1} + \alpha _ {2} - 1, \beta _ {1} + \beta _ {2})$.

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 230-240; manuscript p. 321.

---

### Example (16.7 Normal)

**Depends on:** Definition (16.7 proportionality to a density), Exercise 16.1

**Statement.**
**Example**: Normal

$$
    \begin{aligned}
    \mathrm{N}\left(\mu _ {1}, 1 / \nu _ {1}\right) \times \mathrm{N}\left(\mu _ {2}, 1 / \nu _ {2}\right)
    & \propto \mathrm{N}(\bar{\mu}, 1 / \bar{\nu}) \cr
    \bar{\mu}
    & =\frac{\nu _ {1} \mu _ {1}+\nu _ {2} \mu _ {2}}{\nu _ {1}+\nu _ {2}} \cr
    \bar{\nu} & =\nu _ {1}+\nu _ {2} .
    \end{aligned}
    \qquad (16.1)
$$

Here we have parameterized the normal distribution in terms of the precision $\nu=1 / \sigma^{2}$ rather than the variance. This is commonly done in Bayesian analysis for algebraic convenience. The derivation of this result is algebraic. See Exercise 16.1.

**Note (addendum).** Mathematical completion (omitted proof of (16.1) and multivariate Woodbury precision-matrix extension): Assume $\mu _ {1}, \mu _ {2} \in ℝ$ and strictly positive precisions $\nu _ {1}, \nu _ {2} \gt 0$, so $\bar{\nu} = \nu _ {1} + \nu _ {2} \gt 0$. Completing the square in $x \in ℝ$ gives $\nu _ {1}(x - \mu _ {1})^{2} + \nu _ {2}(x - \mu _ {2})^{2} = \bar{\nu}x^{2} - 2(\nu _ {1}\mu _ {1} + \nu _ {2}\mu _ {2})x + \nu _ {1}\mu _ {1}^{2} + \nu _ {2}\mu _ {2}^{2} = \bar{\nu}(x - \bar{\mu})^{2} + \frac{\nu _ {1}\nu _ {2}}{\bar{\nu}}(\mu _ {1} - \mu _ {2})^{2}$; multiplying by $-1/2$ and exponentiating yields the exact identity $\sqrt{\frac{\nu _ {1}}{2\pi}}e^{-\nu _ {1}(x-\mu _ {1})^{2}/2}\sqrt{\frac{\nu _ {2}}{2\pi}}e^{-\nu _ {2}(x-\mu _ {2})^{2}/2} = \sqrt{\frac{\nu _ {1}\nu _ {2}}{2\pi\bar{\nu}}}\exp(-\frac{\nu _ {1}\nu _ {2}}{2\bar{\nu}}(\mu _ {1}-\mu _ {2})^{2}) \cdot \sqrt{\frac{\bar{\nu}}{2\pi}}e^{-\bar{\nu}(x-\bar{\mu})^{2}/2}$, whose prefactor is strictly positive and independent of $x$. More generally, on $ℝ^{k}$ with symmetric positive definite covariance matrices $\boldsymbol{\Sigma} _ {1}, \boldsymbol{\Sigma} _ {2} \gt 0$ and precision matrices $\boldsymbol{\Lambda} _ {i} = \boldsymbol{\Sigma} _ {i}^{-1} \gt 0$ ($i = 1, 2$), Horn and Johnson (2012, Observation 7.1.3) and Horn and Johnson (2012, Corollary 7.1.7) guarantee that $\bar{\boldsymbol{\Lambda}} := \boldsymbol{\Lambda} _ {1} + \boldsymbol{\Lambda} _ {2} \gt 0$ and $\boldsymbol{\Sigma} _ {1} + \boldsymbol{\Sigma} _ {2} \gt 0$ are symmetric positive definite and invertible, and the Sherman-Morrison-Woodbury identity (Horn and Johnson (2012, Section 0.7.4); companion `hansen_2022_econometrics :: Result (A.6 Woodbury matrix identity)`) gives $\bar{\boldsymbol{\Lambda}}^{-1} = (\boldsymbol{\Sigma} _ {1}^{-1} + \boldsymbol{\Sigma} _ {2}^{-1})^{-1} = \boldsymbol{\Sigma} _ {1} - \boldsymbol{\Sigma} _ {1}(\boldsymbol{\Sigma} _ {1} + \boldsymbol{\Sigma} _ {2})^{-1}\boldsymbol{\Sigma} _ {1} = \boldsymbol{\Sigma} _ {1}(\boldsymbol{\Sigma} _ {1} + \boldsymbol{\Sigma} _ {2})^{-1}\boldsymbol{\Sigma} _ {2}$. Setting $\bar{\mu} := \bar{\boldsymbol{\Lambda}}^{-1}(\boldsymbol{\Lambda} _ {1}\mu _ {1} + \boldsymbol{\Lambda} _ {2}\mu _ {2}) = \mu _ {1} + \boldsymbol{\Sigma} _ {1}(\boldsymbol{\Sigma} _ {1} + \boldsymbol{\Sigma} _ {2})^{-1}(\mu _ {2} - \mu _ {1})$, expanding the quadratic form gives $(x - \mu _ {1})^{\prime}\boldsymbol{\Lambda} _ {1}(x - \mu _ {1}) + (x - \mu _ {2})^{\prime}\boldsymbol{\Lambda} _ {2}(x - \mu _ {2}) = (x - \bar{\mu})^{\prime}\bar{\boldsymbol{\Lambda}}(x - \bar{\mu}) + (\mu _ {1} - \mu _ {2})^{\prime}(\boldsymbol{\Sigma} _ {1} + \boldsymbol{\Sigma} _ {2})^{-1}(\mu _ {1} - \mu _ {2})$ and $\det(\boldsymbol{\Lambda} _ {1})\det(\boldsymbol{\Lambda} _ {2})/\det(\bar{\boldsymbol{\Lambda}}) = \det((\boldsymbol{\Sigma} _ {1} + \boldsymbol{\Sigma} _ {2})^{-1})$, proving $\mathrm{N}(\mu _ {1}, \boldsymbol{\Lambda} _ {1}^{-1}) \times \mathrm{N}(\mu _ {2}, \boldsymbol{\Lambda} _ {2}^{-1}) = \phi _ {k}(\mu _ {1} - \mu _ {2}; 0, \boldsymbol{\Sigma} _ {1} + \boldsymbol{\Sigma} _ {2}) \cdot \mathrm{N}(\bar{\mu}, \bar{\boldsymbol{\Lambda}}^{-1})$.

**Note.** The book defers the derivation to Exercise 16.1, which is marked UNVERIFIED (an exercise posed without a solution). Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 242-255; manuscript p. 322.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Example (16.7 Normal-Gamma)

**Depends on:** Definition (16.6 normal-gamma distribution), Example (16.7 Normal), Example (16.7 Gamma)

**Statement.**
**Example**: Normal-Gamma

$$
    \begin{aligned}
    & \mathop{\mathrm{NormalGamma}}\nolimits\left(\mu _ {1}, \lambda _ {1}, \alpha _ {1}, \beta _ {1}\right) \times \mathop{\mathrm{NormalGamma}}\nolimits\left(\mu _ {2}, \lambda _ {2}, \alpha _ {2}, \beta _ {2}\right) \cr
    & =\mathrm{N}\left(\mu _ {1}, 1 /\left(\lambda _ {1} \nu\right)\right) \times \mathrm{N}\left(\mu _ {2}, 1 /\left(\lambda _ {2} \nu\right)\right) \times \mathop{\mathrm{gamma}}\nolimits\left(\alpha _ {1}, \beta _ {1}\right) \times \mathop{\mathrm{gamma}}\nolimits\left(\alpha _ {2}, \beta _ {2}\right) \cr
    & \propto \mathrm{N}\left(\frac{\lambda _ {1} \mu _ {1}+\lambda _ {2} \mu _ {2}}{\lambda _ {1}+\lambda _ {2}}, \frac{1}{\left(\lambda _ {1}+\lambda _ {2}\right) \nu}\right) \mathop{\mathrm{gamma}}\nolimits\left(\alpha _ {1}+\alpha _ {2}-1, \beta _ {1}+\beta _ {2}\right) \cr
    & =\mathop{\mathrm{NormalGamma}}\nolimits\left(\frac{\lambda _ {1} \mu _ {1}+\lambda _ {2} \mu _ {2}}{\lambda _ {1}+\lambda _ {2}}, \lambda _ {1}+\lambda _ {2}, \alpha _ {1}+\alpha _ {2}-1, \beta _ {1}+\beta _ {2}\right) .
    \end{aligned}
$$

**Note (addendum).** The printed joint product uses gamma shape $\alpha _ 1+\alpha _ 2-1$ and rate $\beta _ 1+\beta _ 2$. Completing the square in the two normal kernels contributes a precision-dependent factor, giving shape $\alpha _ 1+\alpha _ 2-1/2$ and an additional rate term $\lambda _ 1\lambda _ 2(\mu _ 1-\mu _ 2)^2/[2(\lambda _ 1+\lambda _ 2)]$.

**Note (addendum).** Mathematical completion: Assume $\mu _ {1}, \mu _ {2} \in ℝ$, $\lambda _ {1}, \lambda _ {2}, \alpha _ {1}, \alpha _ {2}, \beta _ {1}, \beta _ {2} \gt 0$, and $\alpha _ {1} + \alpha _ {2} \gt 1/2$ on $(x, \nu) \in ℝ \times (0, \infty)$. Because $\nu$ is part of the joint argument $(x, \nu)$ rather than a fixed constant, applying `Example (16.7 Normal)` conditionally on $\nu$ with precisions $\nu _ {i} = \lambda _ {i}\nu$ retains both the $\nu$-dependent prefactor $\sqrt{\lambda _ {1}\nu}\sqrt{\lambda _ {2}\nu}/\sqrt{(\lambda _ {1} + \lambda _ {2})\nu} = \sqrt{\lambda _ {1}\lambda _ {2}/(\lambda _ {1} + \lambda _ {2})}\thinspace\nu^{1/2}$ and the quadratic remainder $\exp(-\nu\frac{\lambda _ {1}\lambda _ {2}(\mu _ {1} - \mu _ {2})^{2}}{2(\lambda _ {1} + \lambda _ {2})})$! Multiplying these $\nu$-factors into the gamma product $\nu^{\alpha _ {1} + \alpha _ {2} - 2}\exp(-(\beta _ {1} + \beta _ {2})\nu)$ yields $\nu^{(\alpha _ {1} + \alpha _ {2} - 1/2) - 1}\exp(-\bar{\beta}\nu)$ with exact rate $\bar{\beta} = \beta _ {1} + \beta _ {2} + \frac{\lambda _ {1}\lambda _ {2}(\mu _ {1} - \mu _ {2})^{2}}{2(\lambda _ {1} + \lambda _ {2})} \gt 0$ and exact shape $\bar{\alpha} = \alpha _ {1} + \alpha _ {2} - 1/2$ (contrast the printed slip $\alpha _ {1} + \alpha _ {2} - 1$ and $\beta _ {1} + \beta _ {2}$), proving proportionality in $(x, \nu)$ to $\mathop{\mathrm{NormalGamma}}\nolimits(\frac{\lambda _ {1}\mu _ {1} + \lambda _ {2}\mu _ {2}}{\lambda _ {1} + \lambda _ {2}}, \lambda _ {1} + \lambda _ {2}, \alpha _ {1} + \alpha _ {2} - 1/2, \bar{\beta})$ if and only if $\alpha _ {1} + \alpha _ {2} \gt 1/2$.

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 257-266; manuscript p. 322.

---

### Example (16.8 Bernoulli posterior shrinkage)

**Depends on:** Result (16.8 beta posterior for Bernoulli sampling)

**Statement.**
To illustrate, Figure 16.1 displays the prior beta $(5,5)$ and two posteriors, the latter calculated with samples of size $n=10$ and $n=30$, respectively, and MLE $\widehat{p}=0.8$ in each. The prior is centered at 0.5 with most probability mass in the center, indicating a prior belief that $p$ is close to $p$. Another way of viewing this is that the Bayes estimator will shrink the MLE towards 0.5. The posterior densities are skewed, with posterior means $\widehat{p}=0.65$ and $\widehat{p}=0.725$, marked by the arrows from the posterior densities to the x-axis. The posterior densities are a mix of the information in the prior and the MLE, with the latter receiving a greater weight with the larger sample size.

*[Figure 16.1: image not reproduced; see manuscript p. 323.]*

Figure 16.1: Posterior for Bernoulli Model

**Note (printed slip).** The text prints “a prior belief that $p$ is close to $p$”; read “a prior belief that $p$ is close to ${0.5}$”, matching the stated prior center.

**Note (addendum).** Mathematical completion: With symmetric prior $\mathop{\mathrm{beta}}\nolimits(5, 5)$ (mean ${5}/(5 + 5) = 0.5$, effective prior sample size $\alpha + \beta = 10$) and $\widehat{p} _ {\mathrm{mle}} = S _ {n}/n = 0.8$, $n = 10$ gives $S _ {10} = 8$, posterior $\mathop{\mathrm{beta}}\nolimits(13, 7)$, mean $\widehat{p} _ {\mathrm{Bayes}} = 13/20 = 0.65$, and mode $(13 - 1)/(20 - 2) = 2/3 \approx 0.667$, while $n = 30$ gives $S _ {30} = 24$, posterior $\mathop{\mathrm{beta}}\nolimits(29, 11)$, mean $\widehat{p} _ {\mathrm{Bayes}} = 29/40 = 0.725$, and mode $28/38 \approx 0.737$. Because a $\mathop{\mathrm{beta}}\nolimits(a, b)$ distribution has third central moment skewness $\frac{2(b - a)\sqrt{a + b + 1}}{(a + b + 2)\sqrt{ab}}$, $a \gt b$ implies both posteriors are negatively (left) skewed, with skewness magnitude shrinking from $-0.351$ ($n = 10$) to $-0.289$ ($n = 30$) in line with `Theorem 16.2`.

**Note.** Section 16.8 Bernoulli Sampling. Source passage: Ch_16/Ch_16.md, lines 322-326; manuscript p. 323.

---

### Example (16.9 prior mean observations)

**Depends on:** Result (16.9 mean with known precision)

**Statement.**
One way of interpreting the prior spread parameter $\bar{\nu}$ is in terms of “number of observations relative to variance”. Suppose that instead of using a prior we added $N=\bar{\nu} / \nu$ observations to the sample, each taking the value $\bar{\mu}$. The sample mean on this augmented sample is $\widehat{\mu} _ {\text {Bayes }}$. Thus one way to imagine selecting $\bar{\nu}$ relative to $\nu$ is to think of prior knowledge in terms of number of observations.

**Note (addendum).** Mathematical completion: Forming an actual augmented sample $(X _ {1}, \dots, X _ {n}, \bar{\mu}, \dots, \bar{\mu})$ of size $n + N$ requires $N = \bar{\nu}/\nu \in ℕ$ to be a positive integer, in which case $(n + N)^{-1}(\sum _ {i=1}^{n} X _ {i} + N\bar{\mu}) = \widehat{\mu} _ {\mathrm{Bayes}}$ and $(n + N)\nu = n\nu + \bar{\nu}$; for general real $\bar{\nu}/\nu \gt 0$, $N = \bar{\nu}/\nu$ acts as a continuous effective prior pseudo-sample size.

**Note.** Section 16.9 Normal Sampling. Source passage: Ch_16/Ch_16.md, lines 366-366; manuscript p. 324.

---

### Example (16.9 prior variance observations)

**Depends on:** Result (16.9 precision with zero mean)

**Statement.**
This prior parameter $\alpha$ can also be interpreted in terms of the number of observations. Suppose we add ${2 \alpha}$ observations to the sample each taking the value $\bar{\sigma}$. The MLE on this augmented sample equals $\widehat{\sigma} _ {\text {Bayes }}^{2}$. Thus the prior parameter $\alpha$ can be interpreted in terms of confidence about $\sigma^{2}$ as measured by number of observations.

**Note (addendum).** Mathematical completion: Literal sample augmentation requires $2\alpha \in ℕ$ to be a positive integer (with ${2\alpha}$ pseudo-observations having average squared value $\bar{\sigma}^{2} = \beta/\alpha$, e.g. $\pm\bar{\sigma}$) and evaluates the known-zero-mean normal MLE $(n + 2\alpha)^{-1}(\sum _ {i=1}^{n} X _ {i}^{2} + 2\alpha\bar{\sigma}^{2}) = \widehat{\sigma} _ {\mathrm{Bayes}}^{2}$ (averaging squared deviations around ${0}$, not around the augmented sample mean); for general real ${\alpha \gt 0}$, ${2\alpha}$ serves as a continuous effective prior degrees-of-freedom parameter.

**Note.** Section 16.9 Normal Sampling. Source passage: Ch_16/Ch_16.md, lines 401-401; manuscript p. 325.

---

### Example (16.9 normal marginal posteriors)

**Depends on:** Result (16.9 marginal posteriors under normal sampling)

**Statement.**
To illustrate, Figure 16.2 displays the marginal prior for $\mu$ and two marginal posteriors, the latter calculated with samples of size $n=10$ and $n=30$, respectively. The MLE are $\widehat{\mu}=1$ and $1 / \widehat{\sigma}^{2}=0.5$. The prior is NormalGamma(0,3,2,2). The marginal priors and posteriors are student t. The posterior means are marked by arrows from the posterior densities to the x-axis, showing how the posterior mean approaches the MLE as $n$ increases.

*[Figure 16.2: image not reproduced; see manuscript p. 326.]*

Figure 16.2: Posterior for Mean in Normal Model

Figure 16.3 displays the marginal prior for $\nu$ and two marginal posteriors, calculated with the same sample sizes, MLE, and prior. The marginal priors and posteriors are gamma distributions. The prior is diffuse so the posterior means are close to the MLE.

*[Figure 16.3: image not reproduced; see manuscript p. 327.]*

Figure 16.3: Posterior for Precision in Normal Model

**Note (addendum).** Mathematical completion: Under the prior $\mathop{\mathrm{NormalGamma}}\nolimits(0, 3, 2, 2)$, the marginal prior on $\mu$ is scaled $t _ {4}$ centered at ${0}$ with squared scale $2/(3 \cdot 2) = 1/3$ (`Result (16.6 scaled t marginal)`) and the marginal prior on $\nu$ is $\mathop{\mathrm{gamma}}\nolimits(2, 2)$ (mean ${1}$, variance ${1}/2$). With $\bar{X} _ {n} = 1$ and $\widehat{\sigma} _ {\mathrm{mle}}^{2} = 2$, the posterior means of $\mu$ are $\widehat{\mu} _ {\mathrm{Bayes}} = 10/13 \approx 0.7692$ ($n = 10$) and $30/33 = 10/11 \approx 0.9091$ ($n = 30$). Using the exact update of `Result (16.9 joint posterior of mean and precision)` ($\alpha _ {n} = n/2 + 2$, $\beta _ {n} = 2 + n + \frac{3n}{2(n + 3)}$), the marginal Student $t$ posteriors have $n + 2\alpha = 14$ and ${34}$ degrees of freedom (versus ${13}$ and ${33}$ printed), and the marginal precision posteriors are $\mathop{\mathrm{gamma}}\nolimits(7, 171/13)$ (mean $91/171 \approx 0.5322$ versus $13/24 \approx 0.5417$ printed) for $n = 10$ and $\mathop{\mathrm{gamma}}\nolimits(17, 367/11)$ (mean $187/367 \approx 0.5095$ versus $33/64 \approx 0.5156$ printed) for $n = 30$.

**Note.** Figure 16.2 is printed on the preceding folio. Its caption follows the paragraph that describes it in this entry. Section 16.9 Normal Sampling. Source passage: Ch_16/Ch_16.md, lines 461-461, 448-450, 463-467; manuscript p. 326-327.

---

### Example (16.10 Normal Mean)

**Depends on:** Result (16.9 marginal posteriors under normal sampling), Definition 16.2, Example (16.9 normal marginal posteriors)

**Statement.**
**Example**: Normal Mean. Consider the normal sampling model with unknown mean $\mu$ and precision $\nu$. The marginal posterior for $\mu$ is scaled student t with mean $\widehat{\mu} _ {\text {Bayes }}$, degrees of freedom $n-1+2 \alpha$, and scale parameter $1 /\left((n+\lambda) \widehat{v} _ {\text {Bayes }}\right)$. Since the student t is a symmetric distribution a HPD credible interval will be symmetric about $\widehat{\mu} _ {\text {Bayes }}$. Thus a $1-\eta$ credible interval equals

$$
    C=\left[\widehat{\mu} _ {\text {Bayes }}-\frac{q _ {1-\eta / 2}}{\sqrt{(n+\lambda) \widehat{v} _ {\text {Bayes }}}}, \quad \widehat{\mu} _ {\text {Bayes }}+\frac{q _ {1-\eta / 2}}{\sqrt{(n+\lambda) \widehat{v} _ {\text {Bayes }}}}\right]
$$

where $q _ {1-\eta / 2}$ is the $1-\eta / 2$ quantile of the student t density with $n-1-2 \alpha$ degrees of freedom. When the prior coefficients $\lambda$ and $\alpha$ are small this is similar to the $1-\eta$ classical (frequentist) confidence interval under normal sampling.

To illustrate, Figure 16.4 displays the posterior density for the mean from Figure 16.2 with $n=10$. The 95\% Bayes credible interval is marked by the horizontal line leading to the arrows to the x-axis. The area under the posterior between these arrows is 95\% and the height of the posterior density at the two endpoints are equal so this is the highest posterior density credible interval. The Bayes estimator (the posterior mean) is marked by the arrow. Also displayed is the MLE and the 95\% classical confidence interval. The latter is marked by the arrows underneath the x-axis. The Bayes credible interval has shorter length than the classical confidence interval because the former utilizes the information in the prior to sharpen inference on the mean.

*[Figure 16.4: image not reproduced; see manuscript p. 329.]*

Figure 16.4: Credible Set for Normal Mean

**Note (printed slip).** The scale parameter and both interval endpoints print $\widehat{v} _ {\mathrm{Bayes}}$ (Latin $v$); read $\widehat{\nu} _ {\mathrm{Bayes}}$, the precision estimator defined in Section 16.9.

**Note (printed slip).** The quantile description gives $n-1-2\alpha$ degrees of freedom where the opening sentence gives $n-1+2\alpha$.

**Note (addendum).** Mathematical completion: Because the standard Student $t _ {r}$ density $g(t) \propto (1 + t^{2}/r)^{-(r + 1)/2}$ ($r \gt 0$; `Definition (3.14 Student t distribution)`) is continuous, even ($g(-t) = g(t){}$), and strictly decreasing in $\vert t\vert$, every nonempty superlevel set of $f(\mu) = \sigma _ {t}^{-1}g((\mu - \widehat{\mu} _ {\mathrm{Bayes}})/\sigma _ {t})$ ($\sigma _ {t} \gt 0$) has the symmetric form $[\widehat{\mu} _ {\mathrm{Bayes}} - c\sigma _ {t}, \widehat{\mu} _ {\mathrm{Bayes}} + c\sigma _ {t}]$, and $ℙ[\vert T _ {r}\vert \le c] = 1 - \eta$ ($\eta \in (0, 1){}$) uniquely determines $c = q _ {1 - \eta/2}$ via $ℙ[T _ {r} \gt c] = \eta/2$ (coinciding here with the equal-tailed credible interval; compare `Result (14.4 exact interval for a normal mean)`). Under the exact posterior update of `Result (16.9 marginal posteriors under normal sampling)`, the degrees of freedom are $r = n + 2\alpha$ and $\widehat{\nu} _ {\mathrm{Bayes}} = \alpha _ {n}/\beta _ {n}$; in Figure 16.4 ($n = 10, \bar{X} _ {10} = 1, \widehat{\sigma} _ {\mathrm{mle}}^{2} = 2$, prior $\mathop{\mathrm{NormalGamma}}\nolimits(0, 3, 2, 2){}$), the printed $t _ {13}$ $95{\char"25}$ HPD interval is $[0.769 - 0.814, 0.769 + 0.814] = [-0.045, 1.583]$ (length ${1.628}$) and the exact $t _ {14}$ $95{\char"25}$ HPD interval is $[-0.046, 1.585]$ (length ${1.631}$), both shorter than the classical $95{\char"25}$ $t _ {9}$ confidence interval $1 \pm 2.262\sqrt{2/9} = [-0.066, 2.066]$ (length ${2.133}$), though under severe prior-data conflict ($\vert\bar{X} _ {n} - \bar{\mu}\vert \gg 1$) the exact rate penalty $\frac{n\lambda}{2(n + \lambda)}(\bar{X} _ {n} - \bar{\mu})^{2}$ in $\beta _ {n}$ inflates $\sigma _ {t}$ and can make the Bayes credible interval wider than the classical $t _ {n-1}$ interval!

**Note.** Section 16.10 Credible Sets. Source passage: Ch_16/Ch_16.md, lines 509-521; manuscript p. 328-329.

---

### Example (16.10 Normal Variance)

**Depends on:** Result (16.9 marginal posteriors under normal sampling), Definition 16.2, Example (16.9 normal marginal posteriors), Example (16.10 Normal Mean)

**Statement.**
**Example**: Normal Variance. Consider the same model but now construct a credible interval for $\nu$. Its marginal posterior is $\chi _ {n-1+2 \alpha}^{2} /\left(n \widehat{\sigma} _ {\text {mle }}^{2}+2 \beta\right)$. Since the posterior is asymmetric the credible set will be asymmetric as well.

To illustrate, Figure 16.5 displays the posterior density for the precision from Figure 16.3 with $n=10$. The 95\% Bayes credible interval is marked by the horizontal line leading to the arrows to the x-axis. In contrast to the previous example, this posterior is asymmetric so the credible set is asymmetric about the posterior mean (the latter is marked by the arrow). Also displayed is the MLE and the 95\% classical confidence interval. The latter is marked by the arrows underneath the x-axis. The Bayes interval has shorter length than the classical interval because the former utilizes the information in the prior. However the difference is not large in this example because the prior is relatively diffuse reflecting low prior confidence in knowledge about the precision.

If a confidence interval is desired for a transformation of the precision this transformation can be applied directly to the endpoints of the credible set. In this example the endpoints are $L=0.17$ and $U=0.96$. Thus the $95 {\char"25}$ HPD credible interval for the variance $\sigma^{2}$ is $[1 / .96,1 / .17]=[1.04,5.88]$ and for the standard deviation is $[1 / \sqrt{.96}, 1 / \sqrt{.17}]=[1.02,2.43]$.

*[Figure 16.5: image not reproduced; see manuscript p. 330.]*

Figure 16.5: Credible Set for Normal Precision

**Note (addendum).** The example calls the reciprocal and inverse-square-root transforms of the precision interval HPD intervals. These monotone transformations preserve posterior probability, but the Jacobians in the transformed densities generally destroy equality of the endpoint densities.

**Note (addendum).** Mathematical completion: Explicitly, if $[L, U]$ ($0 \lt L \lt U$) is the $1 - \eta$ HPD interval for precision $\nu$ satisfying $f _ {\nu}(L) = f _ {\nu}(U)$, then under the strictly decreasing bijection $v = \sigma^{2} = \nu^{-1}$ (`Theorem 2.4`), the Inverse-Gamma posterior density of $\sigma^{2}$ is $f _ {\sigma^{2}}(v) = f _ {\nu}(v^{-1})v^{-2}$, so at the inverted endpoints $v _ {L} = 1/U$ and $v _ {U} = 1/L$ we have $f _ {\sigma^{2}}(1/U)/f _ {\sigma^{2}}(1/L) = (U/L)^{2} \approx (0.9639/0.1708)^{2} \approx 31.8 \ne 1$ (and for $\sigma = \nu^{-1/2}$, $f _ {\sigma}(s) = 2f _ {\nu}(s^{-2})s^{-3}$ gives $f _ {\sigma}(1/\sqrt{U})/f _ {\sigma}(1/\sqrt{L}) = (U/L)^{3/2} \approx 13.4 \ne 1$). Thus $[1.04, 5.88]$ (from $1/0.96 \approx 1.042$ and $1/0.17 \approx 5.882$; unrounded $[1.037, 5.855]$, length ${4.82}$) and $[1.02, 2.43]$ are valid $95{\char"25}$ equal-image credible intervals (note "confidence interval" in the third paragraph is used loosely for credible interval), whereas solving `Procedure (16.10 numerical HPD endpoints)` directly on $f _ {\sigma^{2}}$ gives the true $95{\char"25}$ HPD interval $[0.776, 4.145] \approx [0.78, 4.15]$ (strictly shorter length ${3.37}$ under the printed $\mathop{\mathrm{InverseGamma}}\nolimits(6.5, 12)$ posterior, or $[0.818, 4.078]$ of length ${3.26}$ under the exact $\mathop{\mathrm{InverseGamma}}\nolimits(7, 171/13)$ posterior of `Example (16.9 normal marginal posteriors)`).

**Note.** Section 16.10 Credible Sets. Source passage: Ch_16/Ch_16.md, lines 523-531; manuscript p. 329-330.
