<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch16.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 15 entries (15 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (16.2 normal marginal density)

**Depends on:** Definition (16.2 marginal density), Theorem 5.17

**Statement.**
As an example, suppose a model is $X \sim \mathrm{~N}(\theta, 1)$ with prior $\theta \sim \mathrm{N}(0,1)$. From Theorem 5.17 we can calculate that the joint distribution of $(X, \theta)$ is bivariate normal with mean vector $(0,0)^{\prime}$ and covariance matrix $\left[\begin{array}{ll}2 & 1 \\ 1 & 1\end{array}\right]$. The marginal density of $X$ is $X \sim \mathrm{~N}(0,2)$.

**Note (addendum).** Mathematical completion: Here $X \sim \mathrm{N}(\theta, 1)$ denotes the conditional distribution $X \mid \theta \sim \mathrm{N}(\theta, 1)$. Applying `Theorem 5.17` with $(Y, X_{\mathrm{Thm\,5.17}}) = (X, \theta)$, prior mean $\mu = 0$, prior variance $\Sigma_{XX} = 1$, and conditional variance $\Sigma_{YY} = 1$ gives joint mean $(0, 0)^{\prime}$ and joint covariance $\begin{bmatrix} \Sigma_{YY} + \Sigma_{XX} & \Sigma_{XX} \\ \Sigma_{XX} & \Sigma_{XX} \end{bmatrix} = \begin{bmatrix} 2 & 1 \\ 1 & 1 \end{bmatrix} > 0$, whose first coordinate has marginal distribution $X \sim \mathrm{N}(0, 2)$; equivalently, completing the square $(x - \theta)^{2} + \theta^{2} = 2(\theta - x/2)^{2} + x^{2}/2$ in `Definition (16.2 marginal density)` yields $m(x) = \int_{-\infty}^{\infty} \frac{1}{2\pi}e^{-(\theta - x/2)^{2}}e^{-x^{2}/4}\,d\theta = \frac{1}{\sqrt{4\pi}}e^{-x^{2}/4}$ via `Theorem A.27`.

**Note.** Section 16.2 Bayesian Probability Model. Source passage: Ch_16/Ch_16.md, lines 40-40; manuscript p. 317.

---

### Example (16.3 normal posterior density)

**Depends on:** Example (16.2 normal marginal density), Definition (16.3 posterior density), Theorem 5.17

**Statement.**
Take our earlier example where $X \sim \mathrm{~N}(\theta, 1)$ and $\theta \sim \mathrm{N}(0,1)$. We can calculate from Theorem 5.17 that the posterior density is $\theta \sim \mathrm{N}\left(\frac{X}{2}, \frac{1}{2}\right)$.

**Note (addendum).** Mathematical completion: The notation $\theta \sim \mathrm{N}(X/2, 1/2)$ denotes the conditional posterior distribution $\theta \mid X \sim \mathrm{N}(X/2, 1/2)$. In `Theorem 5.17` with $(Y, X_{\mathrm{Thm\,5.17}}) = (X, \theta)$, $\mu = 0$, $\Sigma_{XX} = 1$, and $\Sigma_{YY} = 1$ (so $\Sigma_{YY} + \Sigma_{XX} = 2 > 0$ is invertible), the conditional mean is $\Sigma_{YY}(\Sigma_{YY} + \Sigma_{XX})^{-1}\mu + \Sigma_{XX}(\Sigma_{YY} + \Sigma_{XX})^{-1}X = \frac{1}{2}(0) + \frac{1}{2}X = \frac{X}{2}$ and the conditional variance is $\Sigma_{XX} - \Sigma_{XX}(\Sigma_{YY} + \Sigma_{XX})^{-1}\Sigma_{XX} = 1 - \frac{1}{2} = \frac{1}{2}$ (matching the precision update $1 + 1 = 2$ of `Result (16.9 mean with known precision)` with $n = \nu = \bar{\nu} = 1$ and $\bar{\mu} = 0$).

**Note.** Section 16.3 Posterior Density. Source passage: Ch_16/Ch_16.md, lines 82-82; manuscript p. 318.

---

### Example (16.4 absolute loss)

**Depends on:** Definition (16.4 Bayes Risk), Definition (16.3 posterior density)

**Statement.**
As another example, for scalar $\theta$ consider absolute loss $\ell(T, \theta)=|T-\theta|$. In this case the Bayes Risk is

$$
R(T \mid X)=\int_{\Theta}|T-\theta| \pi(\theta \mid X) d \theta.
$$

which is minimized by

$$
\widetilde{\theta}_{\text {Bayes }}=\operatorname{median}(\theta \mid X),
$$

the median of the posterior density. Thus the posterior median is the Bayes estimator under absolute loss.

**Note (addendum).** Mathematical completion (omitted proof of posterior median and check-loss quantile optimality): Let $\Pi(\cdot \mid X)$ be any proper posterior probability distribution on $\mathbb{R}$ (discrete, continuous, or mixed, not requiring a Lebesgue density) with finite posterior first moment $\mathbb{E}[|\theta| \mid X] < \infty$ (without which $|T - \theta| \ge |\theta| - |T|$ yields $R(T \mid X) = +\infty$ for all $T \in \mathbb{R}$, as under a Cauchy $t_{1}$ posterior). More generally, fix any quantile level $\tau \in (0, 1)$ and consider the asymmetric check (pinball) loss $\ell_{\tau}(T, \theta) = \rho_{\tau}(\theta - T) := (\theta - T)(\tau - \mathbb{1}\{\theta < T\})$ of companion `hansen_2022_econometrics :: Definition (24.4 check function)`, noting that $\tau = 1/2$ recovers absolute loss $|T - \theta| = 2\rho_{1/2}(\theta - T)$. Since $0 \le \rho_{\tau}(\theta - T) \le \max(\tau, 1 - \tau)(|\theta| + |T|) \in L^{1}(\Pi(\cdot \mid X))$, $R_{\tau}(T \mid X) := \mathbb{E}[\rho_{\tau}(\theta - T) \mid X] < \infty$ for all $T \in \mathbb{R}$. Let $q \in \mathbb{R}$ be any posterior $\tau$-quantile (`Definition (2.9 quantiles and percentiles)`), characterized by $\mathbb{P}[\theta \le q \mid X] \ge \tau$ and $\mathbb{P}[\theta \ge q \mid X] \ge 1 - \tau$ (equivalently $\mathbb{P}[\theta < q \mid X] \le \tau$; for instance $q = \inf\{t \in \mathbb{R} : \mathbb{P}[\theta \le t \mid X] \ge \tau\}$). For any $T > q$, checking the three exhaustive regions $\theta \le q$, $q < \theta \le T$, and $\theta > T$ establishes the exact algebraic identity $\rho_{\tau}(\theta - T) - \rho_{\tau}(\theta - q) = (T - q)(\mathbb{1}\{\theta \le q\} - \tau) + (T - \theta)\mathbb{1}\{q < \theta \le T\}$; taking conditional expectations given $X$ (Bass (2024, Theorem 7.4)) yields $R_{\tau}(T \mid X) - R_{\tau}(q \mid X) = (T - q)(\mathbb{P}[\theta \le q \mid X] - \tau) + \mathbb{E}[(T - \theta)\mathbb{1}\{q < \theta \le T\} \mid X] \ge 0$. Symmetrically, for any $T < q$, $\rho_{\tau}(\theta - T) - \rho_{\tau}(\theta - q) = (q - T)(\tau - \mathbb{1}\{\theta < q\}) + (\theta - T)\mathbb{1}\{T \le \theta < q\}$ yields $R_{\tau}(T \mid X) - R_{\tau}(q \mid X) = (q - T)(\tau - \mathbb{P}[\theta < q \mid X]) + \mathbb{E}[(\theta - T)\mathbb{1}\{T \le \theta < q\} \mid X] \ge 0$ (companion `hansen_2022_econometrics :: Theorem 24.2`; van der Vaart (1998, Example 5.4); Koenker (2005, Section 1.3)). Thus the set of minimizers of $R_{\tau}(T \mid X)$ is precisely the closed interval $[q^{-}(\tau \mid X), q^{+}(\tau \mid X)]$ of posterior $\tau$-quantiles (a unique singleton whenever $t \mapsto \mathbb{P}[\theta \le t \mid X]$ is strictly increasing across $\tau$, e.g. $\pi(\cdot \mid X) > 0$ near $q$); setting $\tau = 1/2$ and multiplying by $2$ proves that every posterior median minimizes $R(T \mid X) = \mathbb{E}[|T - \theta| \mid X]$, and if $\mathbb{E}_{\pi}[|\theta|] < \infty$ under a proper prior, Fubini-Tonelli (Bass (2024, Theorem 11.3)) implies $q(\tau \mid X)$ minimizes integrated Bayes check/absolute risk $r(\pi, T)$.

**Note.** Section 16.4 Bayesian Estimation. Source passage: Ch_16/Ch_16.md, lines 124-136; manuscript p. 319.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Koenker, Roger (2005): *Quantile Regression*, Cambridge University Press. · [DOI 10.1017/cbo9780511754098](https://doi.org/10.1017/cbo9780511754098) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (16.5 normal prior spread)

**Depends on:** Definition (16.5 parametric prior)

**Statement.**
Take the mean $\mu$ from a normal distribution and consider the prior $\mathrm{N}(\bar{\mu}, v)$. The prior is centered at $\bar{\mu}$ and the spread is controlled by $v$. These control the shape of the prior.

**Note (addendum).** Mathematical completion: Requires $\bar{\mu} \in \mathbb{R}$ and strictly positive prior variance $v > 0$ so that $\mathrm{N}(\bar{\mu}, v)$ admits a nondegenerate proper Lebesgue density $(2\pi v)^{-1/2}\exp(-(x - \bar{\mu})^{2}/(2v))$ on $\mathbb{R}$ (whereas $v = 0$ collapses to the atomic point-mass Dirac prior $\delta_{\bar{\mu}}$ imposing the dogmatic restriction $\mu = \bar{\mu}$).

**Note.** Section 16.5 Parametric Priors. Source passage: Ch_16/Ch_16.md, lines 151-151; manuscript p. 320.

---

### Example (16.7 proportional density kernels)

**Depends on:** Definition (16.7 proportionality to a density)

**Statement.**
For example,

1. $g(p)=p^{x}(1-p)^{y}$ is proportional to the beta($1+x, 1+y$) density.
2. $g(\theta)=\theta^{a} \exp (-\theta b)$ is proportional to the gamma $(1+a, b)$ density.
3. $g(\mu)=\exp \left(-a(\mu-b)^{2}\right)$ is proportional to the $\mathrm{N}(b, 1 / 2 a)$ density.

**Note (addendum).** Mathematical completion: Each kernel proportionality holds if and only if the support and integrability bounds below are satisfied (outside which the integral diverges and no proper probability density exists): (1) $p \in (0, 1)$ with $x > -1$ and $y > -1$, so $1 + x > 0$, $1 + y > 0$, and $\int_{0}^{1} p^{x}(1 - p)^{y}\,dp = B(1 + x, 1 + y) \in (0, \infty)$ (`Definition (3.20 beta distribution and beta function)`); (2) $\theta \in (0, \infty)$ with $a > -1$ and $b > 0$, so $1 + a > 0$ and $\int_{0}^{\infty} \theta^{a}e^{-b\theta}\,d\theta = \Gamma(1 + a)/b^{1 + a} \in (0, \infty)$ (`Definition (3.17 gamma distribution)`, `Theorem A.28`); and (3) $\mu \in \mathbb{R}$ with $b \in \mathbb{R}$ and $a > 0$, so variance $(2a)^{-1} > 0$ and $\int_{-\infty}^{\infty} e^{-a(\mu - b)^{2}}\,d\mu = \sqrt{\pi/a} \in (0, \infty)$ (`Theorem A.27`).

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 198-202; manuscript p. 321.

---

### Example (16.7 Beta)

**Depends on:** Definition (16.7 proportionality to a density)

**Statement.**
**Example**: Beta

$$
\begin{aligned}
\operatorname{beta}\left(\alpha_{1}, \beta_{1}\right) \times \operatorname{beta}\left(\alpha_{2}, \beta_{2}\right) & \propto x^{\alpha_{1}-1}(1-x)^{\beta_{1}-1} x^{\alpha_{2}-1}(1-x)^{\beta_{2}-1} \\
& =x^{\alpha_{1}+\alpha_{2}-1}(1-x)^{\beta_{1}+\beta_{2}-1} \\
& \propto \operatorname{beta}\left(\alpha_{1}+\alpha_{2}, \beta_{1}+\beta_{2}\right) .
\end{aligned}
$$

**Note (addendum).** The second row gives the exponents $\alpha_1+\alpha_2-1$ and $\beta_1+\beta_2-1$. Adding the exponents in the first row gives each sum minus two, so the beta parameters in the last row are each one too large.

**Note (addendum).** Mathematical completion: Note a printed exponent typo in the first inline equation (`Note (printed slip)`): multiplying $x^{\alpha_{1}-1}(1-x)^{\beta_{1}-1}$ by $x^{\alpha_{2}-1}(1-x)^{\beta_{2}-1}$ gives $x^{\alpha_{1}+\alpha_{2}-2}(1-x)^{\beta_{1}+\beta_{2}-2} = x^{(\alpha_{1}+\alpha_{2}-1)-1}(1-x)^{(\beta_{1}+\beta_{2}-1)-1}$ (not $-1$). For proper $\operatorname{beta}(\alpha_{i}, \beta_{i})$ densities ($\alpha_{i} > 0, \beta_{i} > 0$, $i = 1, 2$) on $x \in (0, 1)$, this product kernel is integrable on $(0, 1)$ and proportional to $\operatorname{beta}(\alpha_{1} + \alpha_{2} - 1, \beta_{1} + \beta_{2} - 1)$ if and only if $\alpha_{1} + \alpha_{2} > 1$ and $\beta_{1} + \beta_{2} > 1$, with normalizing constant $B(\alpha_{1} + \alpha_{2} - 1, \beta_{1} + \beta_{2} - 1)/[B(\alpha_{1}, \beta_{1})B(\alpha_{2}, \beta_{2})]$ (for example, when $\alpha_{1} = \alpha_{2} = 1/2$ and $\beta_{1} = \beta_{2} = 1$, the product equals $\pi^{-2}x^{-1}$, whose integral over $(0, 1)$ is $+\infty$).

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 220-228; manuscript p. 321.

---

### Example (16.7 Gamma)

**Depends on:** Definition (16.7 proportionality to a density)

**Statement.**
**Example**: Gamma

$$
\begin{aligned}
\operatorname{gamma}\left(\alpha_{1}, \beta_{1}\right) \times \operatorname{gamma}\left(\alpha_{2}, \beta_{2}\right) & \propto x^{\alpha_{1}-1} \exp \left(-x \beta_{1}\right) x^{\alpha_{2}-1} \exp \left(-x \beta_{2}\right) \\
& =x^{\alpha_{1}+\alpha_{2}-2} \exp \left(-x\left(\beta_{1}+\beta_{2}\right)\right) \\
& \propto \operatorname{gamma}\left(\alpha_{1}+\alpha_{2}-1, \beta_{1}+\beta_{2}\right)
\end{aligned}
$$

if $\alpha_{1}+\alpha_{2}>1$.

**Note (addendum).** Mathematical completion: Requires $\alpha_{1}, \alpha_{2}, \beta_{1}, \beta_{2} > 0$ on support $x \in (0, \infty)$; then $\beta_{1} + \beta_{2} > 0$ holds automatically, and $\alpha_{1} + \alpha_{2} > 1$ is necessary and sufficient for $\int_{0}^{\infty} x^{\alpha_{1}+\alpha_{2}-2}e^{-(\beta_{1}+\beta_{2})x}\,dx = \Gamma(\alpha_{1} + \alpha_{2} - 1)/(\beta_{1} + \beta_{2})^{\alpha_{1} + \alpha_{2} - 1} < \infty$ (`Theorem A.28`), with exact product identity $\operatorname{gamma}(\alpha_{1}, \beta_{1})\operatorname{gamma}(\alpha_{2}, \beta_{2}) = \frac{\beta_{1}^{\alpha_{1}}\beta_{2}^{\alpha_{2}}\Gamma(\alpha_{1}+\alpha_{2}-1)}{\Gamma(\alpha_{1})\Gamma(\alpha_{2})(\beta_{1}+\beta_{2})^{\alpha_{1}+\alpha_{2}-1}}\operatorname{gamma}(\alpha_{1} + \alpha_{2} - 1, \beta_{1} + \beta_{2})$.

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 230-240; manuscript p. 321.

---

### Example (16.7 Normal)

**Depends on:** Definition (16.7 proportionality to a density), Exercise 16.1

**Statement.**
**Example**: Normal

$$
\begin{aligned}
\mathrm{N}\left(\mu_{1}, 1 / \nu_{1}\right) \times \mathrm{N}\left(\mu_{2}, 1 / \nu_{2}\right)
& \propto \mathrm{N}(\bar{\mu}, 1 / \bar{\nu}) \\
\bar{\mu}
& =\frac{\nu_{1} \mu_{1}+\nu_{2} \mu_{2}}{\nu_{1}+\nu_{2}} \\
\bar{\nu} & =\nu_{1}+\nu_{2} .
\end{aligned}
\tag{16.1}
$$

Here we have parameterized the normal distribution in terms of the precision $\nu=1 / \sigma^{2}$ rather than the variance. This is commonly done in Bayesian analysis for algebraic convenience. The derivation of this result is algebraic. See Exercise 16.1.

**Note (addendum).** Mathematical completion (omitted proof of (16.1) and multivariate Woodbury precision-matrix extension): Assume $\mu_{1}, \mu_{2} \in \mathbb{R}$ and strictly positive precisions $\nu_{1}, \nu_{2} > 0$, so $\bar{\nu} = \nu_{1} + \nu_{2} > 0$. Completing the square in $x \in \mathbb{R}$ gives $\nu_{1}(x - \mu_{1})^{2} + \nu_{2}(x - \mu_{2})^{2} = \bar{\nu}x^{2} - 2(\nu_{1}\mu_{1} + \nu_{2}\mu_{2})x + \nu_{1}\mu_{1}^{2} + \nu_{2}\mu_{2}^{2} = \bar{\nu}(x - \bar{\mu})^{2} + \frac{\nu_{1}\nu_{2}}{\bar{\nu}}(\mu_{1} - \mu_{2})^{2}$; multiplying by $-1/2$ and exponentiating yields the exact identity $\sqrt{\frac{\nu_{1}}{2\pi}}e^{-\nu_{1}(x-\mu_{1})^{2}/2}\sqrt{\frac{\nu_{2}}{2\pi}}e^{-\nu_{2}(x-\mu_{2})^{2}/2} = \sqrt{\frac{\nu_{1}\nu_{2}}{2\pi\bar{\nu}}}\exp(-\frac{\nu_{1}\nu_{2}}{2\bar{\nu}}(\mu_{1}-\mu_{2})^{2}) \cdot \sqrt{\frac{\bar{\nu}}{2\pi}}e^{-\bar{\nu}(x-\bar{\mu})^{2}/2}$, whose prefactor is strictly positive and independent of $x$. More generally, on $\mathbb{R}^{k}$ with symmetric positive definite covariance matrices $\boldsymbol{\Sigma}_{1}, \boldsymbol{\Sigma}_{2} > 0$ and precision matrices $\boldsymbol{\Lambda}_{i} = \boldsymbol{\Sigma}_{i}^{-1} > 0$ ($i = 1, 2$), Horn and Johnson (2012, Observation 7.1.3) and Horn and Johnson (2012, Corollary 7.1.7) guarantee that $\bar{\boldsymbol{\Lambda}} := \boldsymbol{\Lambda}_{1} + \boldsymbol{\Lambda}_{2} > 0$ and $\boldsymbol{\Sigma}_{1} + \boldsymbol{\Sigma}_{2} > 0$ are symmetric positive definite and invertible, and the Sherman-Morrison-Woodbury identity (Horn and Johnson (2012, Section 0.7.4); companion `hansen_2022_econometrics :: Result (A.6 Woodbury matrix identity)`) gives $\bar{\boldsymbol{\Lambda}}^{-1} = (\boldsymbol{\Sigma}_{1}^{-1} + \boldsymbol{\Sigma}_{2}^{-1})^{-1} = \boldsymbol{\Sigma}_{1} - \boldsymbol{\Sigma}_{1}(\boldsymbol{\Sigma}_{1} + \boldsymbol{\Sigma}_{2})^{-1}\boldsymbol{\Sigma}_{1} = \boldsymbol{\Sigma}_{1}(\boldsymbol{\Sigma}_{1} + \boldsymbol{\Sigma}_{2})^{-1}\boldsymbol{\Sigma}_{2}$. Setting $\bar{\mu} := \bar{\boldsymbol{\Lambda}}^{-1}(\boldsymbol{\Lambda}_{1}\mu_{1} + \boldsymbol{\Lambda}_{2}\mu_{2}) = \mu_{1} + \boldsymbol{\Sigma}_{1}(\boldsymbol{\Sigma}_{1} + \boldsymbol{\Sigma}_{2})^{-1}(\mu_{2} - \mu_{1})$, expanding the quadratic form gives $(x - \mu_{1})^{\prime}\boldsymbol{\Lambda}_{1}(x - \mu_{1}) + (x - \mu_{2})^{\prime}\boldsymbol{\Lambda}_{2}(x - \mu_{2}) = (x - \bar{\mu})^{\prime}\bar{\boldsymbol{\Lambda}}(x - \bar{\mu}) + (\mu_{1} - \mu_{2})^{\prime}(\boldsymbol{\Sigma}_{1} + \boldsymbol{\Sigma}_{2})^{-1}(\mu_{1} - \mu_{2})$ and $\det(\boldsymbol{\Lambda}_{1})\det(\boldsymbol{\Lambda}_{2})/\det(\bar{\boldsymbol{\Lambda}}) = \det((\boldsymbol{\Sigma}_{1} + \boldsymbol{\Sigma}_{2})^{-1})$, proving $\mathrm{N}(\mu_{1}, \boldsymbol{\Lambda}_{1}^{-1}) \times \mathrm{N}(\mu_{2}, \boldsymbol{\Lambda}_{2}^{-1}) = \phi_{k}(\mu_{1} - \mu_{2}; 0, \boldsymbol{\Sigma}_{1} + \boldsymbol{\Sigma}_{2}) \cdot \mathrm{N}(\bar{\mu}, \bar{\boldsymbol{\Lambda}}^{-1})$.

**Note.** The book defers the derivation to Exercise 16.1, which is marked UNVERIFIED (an exercise posed without a solution). Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 242-255; manuscript p. 322.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Example (16.7 Normal-Gamma)

**Depends on:** Definition (16.6 normal-gamma distribution), Example (16.7 Normal), Example (16.7 Gamma)

**Statement.**
**Example**: Normal-Gamma

$$
\begin{aligned}
& \operatorname{NormalGamma}\left(\mu_{1}, \lambda_{1}, \alpha_{1}, \beta_{1}\right) \times \operatorname{NormalGamma}\left(\mu_{2}, \lambda_{2}, \alpha_{2}, \beta_{2}\right) \\
& =\mathrm{N}\left(\mu_{1}, 1 /\left(\lambda_{1} \nu\right)\right) \times \mathrm{N}\left(\mu_{2}, 1 /\left(\lambda_{2} \nu\right)\right) \times \operatorname{gamma}\left(\alpha_{1}, \beta_{1}\right) \times \operatorname{gamma}\left(\alpha_{2}, \beta_{2}\right) \\
& \propto \mathrm{N}\left(\frac{\lambda_{1} \mu_{1}+\lambda_{2} \mu_{2}}{\lambda_{1}+\lambda_{2}}, \frac{1}{\left(\lambda_{1}+\lambda_{2}\right) \nu}\right) \operatorname{gamma}\left(\alpha_{1}+\alpha_{2}-1, \beta_{1}+\beta_{2}\right) \\
& =\operatorname{NormalGamma}\left(\frac{\lambda_{1} \mu_{1}+\lambda_{2} \mu_{2}}{\lambda_{1}+\lambda_{2}}, \lambda_{1}+\lambda_{2}, \alpha_{1}+\alpha_{2}-1, \beta_{1}+\beta_{2}\right) .
\end{aligned}
$$

**Note (addendum).** The printed joint product uses gamma shape $\alpha_1+\alpha_2-1$ and rate $\beta_1+\beta_2$. Completing the square in the two normal kernels contributes a precision-dependent factor, giving shape $\alpha_1+\alpha_2-1/2$ and an additional rate term $\lambda_1\lambda_2(\mu_1-\mu_2)^2/[2(\lambda_1+\lambda_2)]$.

**Note (addendum).** Mathematical completion: Assume $\mu_{1}, \mu_{2} \in \mathbb{R}$, $\lambda_{1}, \lambda_{2}, \alpha_{1}, \alpha_{2}, \beta_{1}, \beta_{2} > 0$, and $\alpha_{1} + \alpha_{2} > 1/2$ on $(x, \nu) \in \mathbb{R} \times (0, \infty)$. Because $\nu$ is part of the joint argument $(x, \nu)$ rather than a fixed constant, applying `Example (16.7 Normal)` conditionally on $\nu$ with precisions $\nu_{i} = \lambda_{i}\nu$ retains both the $\nu$-dependent prefactor $\sqrt{\lambda_{1}\nu}\sqrt{\lambda_{2}\nu}/\sqrt{(\lambda_{1} + \lambda_{2})\nu} = \sqrt{\lambda_{1}\lambda_{2}/(\lambda_{1} + \lambda_{2})}\,\nu^{1/2}$ and the quadratic remainder $\exp(-\nu\frac{\lambda_{1}\lambda_{2}(\mu_{1} - \mu_{2})^{2}}{2(\lambda_{1} + \lambda_{2})})$! Multiplying these $\nu$-factors into the gamma product $\nu^{\alpha_{1} + \alpha_{2} - 2}\exp(-(\beta_{1} + \beta_{2})\nu)$ yields $\nu^{(\alpha_{1} + \alpha_{2} - 1/2) - 1}\exp(-\bar{\beta}\nu)$ with exact rate $\bar{\beta} = \beta_{1} + \beta_{2} + \frac{\lambda_{1}\lambda_{2}(\mu_{1} - \mu_{2})^{2}}{2(\lambda_{1} + \lambda_{2})} > 0$ and exact shape $\bar{\alpha} = \alpha_{1} + \alpha_{2} - 1/2$ (contrast the printed slip $\alpha_{1} + \alpha_{2} - 1$ and $\beta_{1} + \beta_{2}$), proving proportionality in $(x, \nu)$ to $\operatorname{NormalGamma}(\frac{\lambda_{1}\mu_{1} + \lambda_{2}\mu_{2}}{\lambda_{1} + \lambda_{2}}, \lambda_{1} + \lambda_{2}, \alpha_{1} + \alpha_{2} - 1/2, \bar{\beta})$ if and only if $\alpha_{1} + \alpha_{2} > 1/2$.

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 257-266; manuscript p. 322.

---

### Example (16.8 Bernoulli posterior shrinkage)

**Depends on:** Result (16.8 beta posterior for Bernoulli sampling)

**Statement.**
To illustrate, Figure 16.1 displays the prior beta $(5,5)$ and two posteriors, the latter calculated with samples of size $n=10$ and $n=30$, respectively, and MLE $\widehat{p}=0.8$ in each. The prior is centered at 0.5 with most probability mass in the center, indicating a prior belief that $p$ is close to $p$. Another way of viewing this is that the Bayes estimator will shrink the MLE towards 0.5. The posterior densities are skewed, with posterior means $\widehat{p}=0.65$ and $\widehat{p}=0.725$, marked by the arrows from the posterior densities to the x-axis. The posterior densities are a mix of the information in the prior and the MLE, with the latter receiving a greater weight with the larger sample size.

*[Figure 16.1: image not reproduced; see manuscript p. 323.]*

Figure 16.1: Posterior for Bernoulli Model

**Note (printed slip).** The text prints “a prior belief that $p$ is close to $p$”; read “a prior belief that $p$ is close to $0.5$”, matching the stated prior center.

**Note (addendum).** Mathematical completion: With symmetric prior $\operatorname{beta}(5, 5)$ (mean $5/(5 + 5) = 0.5$, effective prior sample size $\alpha + \beta = 10$) and $\widehat{p}_{\mathrm{mle}} = S_{n}/n = 0.8$, $n = 10$ gives $S_{10} = 8$, posterior $\operatorname{beta}(13, 7)$, mean $\widehat{p}_{\mathrm{Bayes}} = 13/20 = 0.65$, and mode $(13 - 1)/(20 - 2) = 2/3 \approx 0.667$, while $n = 30$ gives $S_{30} = 24$, posterior $\operatorname{beta}(29, 11)$, mean $\widehat{p}_{\mathrm{Bayes}} = 29/40 = 0.725$, and mode $28/38 \approx 0.737$. Because a $\operatorname{beta}(a, b)$ distribution has third central moment skewness $\frac{2(b - a)\sqrt{a + b + 1}}{(a + b + 2)\sqrt{ab}}$, $a > b$ implies both posteriors are negatively (left) skewed, with skewness magnitude shrinking from $-0.351$ ($n = 10$) to $-0.289$ ($n = 30$) in line with `Theorem 16.2`.

**Note.** Section 16.8 Bernoulli Sampling. Source passage: Ch_16/Ch_16.md, lines 322-326; manuscript p. 323.

---

### Example (16.9 prior mean observations)

**Depends on:** Result (16.9 mean with known precision)

**Statement.**
One way of interpreting the prior spread parameter $\bar{\nu}$ is in terms of “number of observations relative to variance”. Suppose that instead of using a prior we added $N=\bar{\nu} / \nu$ observations to the sample, each taking the value $\bar{\mu}$. The sample mean on this augmented sample is $\widehat{\mu}_{\text {Bayes }}$. Thus one way to imagine selecting $\bar{\nu}$ relative to $\nu$ is to think of prior knowledge in terms of number of observations.

**Note (addendum).** Mathematical completion: Forming an actual augmented sample $(X_{1}, \dots, X_{n}, \bar{\mu}, \dots, \bar{\mu})$ of size $n + N$ requires $N = \bar{\nu}/\nu \in \mathbb{N}$ to be a positive integer, in which case $(n + N)^{-1}(\sum_{i=1}^{n} X_{i} + N\bar{\mu}) = \widehat{\mu}_{\mathrm{Bayes}}$ and $(n + N)\nu = n\nu + \bar{\nu}$; for general real $\bar{\nu}/\nu > 0$, $N = \bar{\nu}/\nu$ acts as a continuous effective prior pseudo-sample size.

**Note.** Section 16.9 Normal Sampling. Source passage: Ch_16/Ch_16.md, lines 366-366; manuscript p. 324.

---

### Example (16.9 prior variance observations)

**Depends on:** Result (16.9 precision with zero mean)

**Statement.**
This prior parameter $\alpha$ can also be interpreted in terms of the number of observations. Suppose we add $2 \alpha$ observations to the sample each taking the value $\bar{\sigma}$. The MLE on this augmented sample equals $\widehat{\sigma}_{\text {Bayes }}^{2}$. Thus the prior parameter $\alpha$ can be interpreted in terms of confidence about $\sigma^{2}$ as measured by number of observations.

**Note (addendum).** Mathematical completion: Literal sample augmentation requires $2\alpha \in \mathbb{N}$ to be a positive integer (with $2\alpha$ pseudo-observations having average squared value $\bar{\sigma}^{2} = \beta/\alpha$, e.g. $\pm\bar{\sigma}$) and evaluates the known-zero-mean normal MLE $(n + 2\alpha)^{-1}(\sum_{i=1}^{n} X_{i}^{2} + 2\alpha\bar{\sigma}^{2}) = \widehat{\sigma}_{\mathrm{Bayes}}^{2}$ (averaging squared deviations around $0$, not around the augmented sample mean); for general real $\alpha > 0$, $2\alpha$ serves as a continuous effective prior degrees-of-freedom parameter.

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

**Note (addendum).** Mathematical completion: Under the prior $\operatorname{NormalGamma}(0, 3, 2, 2)$, the marginal prior on $\mu$ is scaled $t_{4}$ centered at $0$ with squared scale $2/(3 \cdot 2) = 1/3$ (`Result (16.6 scaled t marginal)`) and the marginal prior on $\nu$ is $\operatorname{gamma}(2, 2)$ (mean $1$, variance $1/2$). With $\bar{X}_{n} = 1$ and $\widehat{\sigma}_{\mathrm{mle}}^{2} = 2$, the posterior means of $\mu$ are $\widehat{\mu}_{\mathrm{Bayes}} = 10/13 \approx 0.7692$ ($n = 10$) and $30/33 = 10/11 \approx 0.9091$ ($n = 30$). Using the exact update of `Result (16.9 joint posterior of mean and precision)` ($\alpha_{n} = n/2 + 2$, $\beta_{n} = 2 + n + \frac{3n}{2(n + 3)}$), the marginal Student $t$ posteriors have $n + 2\alpha = 14$ and $34$ degrees of freedom (versus $13$ and $33$ printed), and the marginal precision posteriors are $\operatorname{gamma}(7, 171/13)$ (mean $91/171 \approx 0.5322$ versus $13/24 \approx 0.5417$ printed) for $n = 10$ and $\operatorname{gamma}(17, 367/11)$ (mean $187/367 \approx 0.5095$ versus $33/64 \approx 0.5156$ printed) for $n = 30$.

**Note.** Figure 16.2 is printed on the preceding folio. Its caption follows the paragraph that describes it in this entry. Section 16.9 Normal Sampling. Source passage: Ch_16/Ch_16.md, lines 461-461, 448-450, 463-467; manuscript p. 326-327.

---

### Example (16.10 Normal Mean)

**Depends on:** Result (16.9 marginal posteriors under normal sampling), Definition 16.2, Example (16.9 normal marginal posteriors)

**Statement.**
**Example**: Normal Mean. Consider the normal sampling model with unknown mean $\mu$ and precision $\nu$. The marginal posterior for $\mu$ is scaled student t with mean $\widehat{\mu}_{\text {Bayes }}$, degrees of freedom $n-1+2 \alpha$, and scale parameter $1 /\left((n+\lambda) \widehat{v}_{\text {Bayes }}\right)$. Since the student t is a symmetric distribution a HPD credible interval will be symmetric about $\widehat{\mu}_{\text {Bayes }}$. Thus a $1-\eta$ credible interval equals

$$
C=\left[\widehat{\mu}_{\text {Bayes }}-\frac{q_{1-\eta / 2}}{\sqrt{(n+\lambda) \widehat{v}_{\text {Bayes }}}}, \quad \widehat{\mu}_{\text {Bayes }}+\frac{q_{1-\eta / 2}}{\sqrt{(n+\lambda) \widehat{v}_{\text {Bayes }}}}\right]
$$

where $q_{1-\eta / 2}$ is the $1-\eta / 2$ quantile of the student t density with $n-1-2 \alpha$ degrees of freedom. When the prior coefficients $\lambda$ and $\alpha$ are small this is similar to the $1-\eta$ classical (frequentist) confidence interval under normal sampling.

To illustrate, Figure 16.4 displays the posterior density for the mean from Figure 16.2 with $n=10$. The 95\% Bayes credible interval is marked by the horizontal line leading to the arrows to the x-axis. The area under the posterior between these arrows is 95\% and the height of the posterior density at the two endpoints are equal so this is the highest posterior density credible interval. The Bayes estimator (the posterior mean) is marked by the arrow. Also displayed is the MLE and the 95\% classical confidence interval. The latter is marked by the arrows underneath the x-axis. The Bayes credible interval has shorter length than the classical confidence interval because the former utilizes the information in the prior to sharpen inference on the mean.

*[Figure 16.4: image not reproduced; see manuscript p. 329.]*

Figure 16.4: Credible Set for Normal Mean

**Note (printed slip).** The scale parameter and both interval endpoints print $\widehat{v}_{\mathrm{Bayes}}$ (Latin $v$); read $\widehat{\nu}_{\mathrm{Bayes}}$, the precision estimator defined in Section 16.9.

**Note (printed slip).** The quantile description gives $n-1-2\alpha$ degrees of freedom where the opening sentence gives $n-1+2\alpha$.

**Note (addendum).** Mathematical completion: Because the standard Student $t_{r}$ density $g(t) \propto (1 + t^{2}/r)^{-(r + 1)/2}$ ($r > 0$; `Definition (3.14 Student t distribution)`) is continuous, even ($g(-t) = g(t)$), and strictly decreasing in $|t|$, every nonempty superlevel set of $f(\mu) = \sigma_{t}^{-1}g((\mu - \widehat{\mu}_{\mathrm{Bayes}})/\sigma_{t})$ ($\sigma_{t} > 0$) has the symmetric form $[\widehat{\mu}_{\mathrm{Bayes}} - c\sigma_{t}, \widehat{\mu}_{\mathrm{Bayes}} + c\sigma_{t}]$, and $\mathbb{P}[|T_{r}| \le c] = 1 - \eta$ ($\eta \in (0, 1)$) uniquely determines $c = q_{1 - \eta/2}$ via $\mathbb{P}[T_{r} > c] = \eta/2$ (coinciding here with the equal-tailed credible interval; compare `Result (14.4 exact interval for a normal mean)`). Under the exact posterior update of `Result (16.9 marginal posteriors under normal sampling)`, the degrees of freedom are $r = n + 2\alpha$ and $\widehat{\nu}_{\mathrm{Bayes}} = \alpha_{n}/\beta_{n}$; in Figure 16.4 ($n = 10, \bar{X}_{10} = 1, \widehat{\sigma}_{\mathrm{mle}}^{2} = 2$, prior $\operatorname{NormalGamma}(0, 3, 2, 2)$), the printed $t_{13}$ $95\%$ HPD interval is $[0.769 - 0.814, 0.769 + 0.814] = [-0.045, 1.583]$ (length $1.628$) and the exact $t_{14}$ $95\%$ HPD interval is $[-0.046, 1.585]$ (length $1.631$), both shorter than the classical $95\%$ $t_{9}$ confidence interval $1 \pm 2.262\sqrt{2/9} = [-0.066, 2.066]$ (length $2.133$), though under severe prior-data conflict ($|\bar{X}_{n} - \bar{\mu}| \gg 1$) the exact rate penalty $\frac{n\lambda}{2(n + \lambda)}(\bar{X}_{n} - \bar{\mu})^{2}$ in $\beta_{n}$ inflates $\sigma_{t}$ and can make the Bayes credible interval wider than the classical $t_{n-1}$ interval!

**Note.** Section 16.10 Credible Sets. Source passage: Ch_16/Ch_16.md, lines 509-521; manuscript p. 328-329.

---

### Example (16.10 Normal Variance)

**Depends on:** Result (16.9 marginal posteriors under normal sampling), Definition 16.2, Example (16.9 normal marginal posteriors), Example (16.10 Normal Mean)

**Statement.**
**Example**: Normal Variance. Consider the same model but now construct a credible interval for $\nu$. Its marginal posterior is $\chi_{n-1+2 \alpha}^{2} /\left(n \widehat{\sigma}_{\text {mle }}^{2}+2 \beta\right)$. Since the posterior is asymmetric the credible set will be asymmetric as well.

To illustrate, Figure 16.5 displays the posterior density for the precision from Figure 16.3 with $n=10$. The 95\% Bayes credible interval is marked by the horizontal line leading to the arrows to the x-axis. In contrast to the previous example, this posterior is asymmetric so the credible set is asymmetric about the posterior mean (the latter is marked by the arrow). Also displayed is the MLE and the 95\% classical confidence interval. The latter is marked by the arrows underneath the x-axis. The Bayes interval has shorter length than the classical interval because the former utilizes the information in the prior. However the difference is not large in this example because the prior is relatively diffuse reflecting low prior confidence in knowledge about the precision.

If a confidence interval is desired for a transformation of the precision this transformation can be applied directly to the endpoints of the credible set. In this example the endpoints are $L=0.17$ and $U=0.96$. Thus the $95 \%$ HPD credible interval for the variance $\sigma^{2}$ is $[1 / .96,1 / .17]=[1.04,5.88]$ and for the standard deviation is $[1 / \sqrt{.96}, 1 / \sqrt{.17}]=[1.02,2.43]$.

*[Figure 16.5: image not reproduced; see manuscript p. 330.]*

Figure 16.5: Credible Set for Normal Precision

**Note (addendum).** The example calls the reciprocal and inverse-square-root transforms of the precision interval HPD intervals. These monotone transformations preserve posterior probability, but the Jacobians in the transformed densities generally destroy equality of the endpoint densities.

**Note (addendum).** Mathematical completion: Explicitly, if $[L, U]$ ($0 < L < U$) is the $1 - \eta$ HPD interval for precision $\nu$ satisfying $f_{\nu}(L) = f_{\nu}(U)$, then under the strictly decreasing bijection $v = \sigma^{2} = \nu^{-1}$ (`Theorem 2.4`), the Inverse-Gamma posterior density of $\sigma^{2}$ is $f_{\sigma^{2}}(v) = f_{\nu}(v^{-1})v^{-2}$, so at the inverted endpoints $v_{L} = 1/U$ and $v_{U} = 1/L$ we have $f_{\sigma^{2}}(1/U)/f_{\sigma^{2}}(1/L) = (U/L)^{2} \approx (0.9639/0.1708)^{2} \approx 31.8 \ne 1$ (and for $\sigma = \nu^{-1/2}$, $f_{\sigma}(s) = 2f_{\nu}(s^{-2})s^{-3}$ gives $f_{\sigma}(1/\sqrt{U})/f_{\sigma}(1/\sqrt{L}) = (U/L)^{3/2} \approx 13.4 \ne 1$). Thus $[1.04, 5.88]$ (from $1/0.96 \approx 1.042$ and $1/0.17 \approx 5.882$; unrounded $[1.037, 5.855]$, length $4.82$) and $[1.02, 2.43]$ are valid $95\%$ equal-image credible intervals (note "confidence interval" in the third paragraph is used loosely for credible interval), whereas solving `Procedure (16.10 numerical HPD endpoints)` directly on $f_{\sigma^{2}}$ gives the true $95\%$ HPD interval $[0.776, 4.145] \approx [0.78, 4.15]$ (strictly shorter length $3.37$ under the printed $\operatorname{InverseGamma}(6.5, 12)$ posterior, or $[0.818, 4.078]$ of length $3.26$ under the exact $\operatorname{InverseGamma}(7, 171/13)$ posterior of `Example (16.9 normal marginal posteriors)`).

**Note.** Section 16.10 Credible Sets. Source passage: Ch_16/Ch_16.md, lines 523-531; manuscript p. 329-330.
