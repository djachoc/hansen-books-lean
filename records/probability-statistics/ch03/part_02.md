[Probability and Statistics: records](../README.md) / [`ch03`](../ch03.md) / part 2 of 3

### Definition (3.11 generalized exponential distribution)

**Depends on:** Definition A.20

**Statement.**
A **Generalized Exponential (GED)** random variable has density

$$
    \begin{aligned}
    f(x \mid \lambda, r) & =\frac{1}{2 \Gamma(1 / r) \lambda} \exp \left(-\left\vert\frac{x}{\lambda}\right\vert^{r}\right), \quad x \in ℝ \cr
    \lambda & \gt0 \cr
    r & \gt0
    \end{aligned}
$$

where $\Gamma(\alpha)$ is the gamma function (Definition A.20).

**Note (addendum).** The density is printed with the constant $1/(2\Gamma(1/r)\lambda)$. With that constant the function integrates to ${1}/r$, so it has unit mass only when $r=1$; unit mass in general requires $r/(2\Gamma(1/r)\lambda)$, which equals $1/(2\Gamma(1+1/r)\lambda)$.

**Note (addendum).** Mathematical completion: Substituting $u = (x/\lambda)^{r}$ ($dx = \frac{\lambda}{r}u^{1/r - 1}\thinspace du$) on $(0, \infty)$ for ${\lambda \gt 0}$ and $r \gt 0$ yields $\int _ {-\infty}^{\infty} \exp(-\vert x/\lambda\vert^{r})\thinspace dx = \frac{2\lambda}{r}\int _ {0}^{\infty} u^{1/r - 1}e^{-u}\thinspace du = \frac{2\lambda}{r}\Gamma(1/r) = 2\lambda\Gamma(1 + 1/r)$ by Definition A.20 and part 2 of Theorem A.28, proving that the printed prefactor $\frac{1}{2\Gamma(1/r)\lambda}$ integrates to ${1}/r$ and the properly normalized Subbotin / exponential-power density is $f _ {\mathrm{GED}}(x \mid \lambda, r) = \frac{r}{2\Gamma(1/r)\lambda}\exp(-\vert x/\lambda\vert^{r}) = \frac{1}{2\Gamma(1+1/r)\lambda}\exp(-\vert x/\lambda\vert^{r})$ (Subbotin (1923); Box and Tiao (1973); Johnson, Kotz, and Balakrishnan (1995, Chapter 24)). Under $f _ {\mathrm{GED}}$, setting $r = 1$ ($\Gamma(1) = 1$) recovers the double exponential density $\frac{1}{2\lambda}\exp(-\vert x\vert/\lambda)$ of `Definition (3.10 double exponential distribution)`, setting $r = 2$ and $\lambda = \sqrt{2}\sigma$ ($\Gamma(1/2) = \sqrt{\pi}$ by part 5 of Theorem A.28) recovers the $\mathrm{N}(0, \sigma^{2})$ density $\frac{1}{\sqrt{2\pi\sigma^{2}}}\exp(-x^{2}/(2\sigma^{2}))$ of `Definition (3.12 normal distribution)`, and letting $r \to \infty$ converges pointwise on $ℝ \setminus \lbrace\pm\lambda\rbrace$ (and in $L^{1}(ℝ){}$) to the $U[-\lambda, \lambda]$ density $\frac{1}{2\lambda}\mathbb{1}\lbrace\vert x\vert \lt \lambda\rbrace$. By the same $u$-substitution, $𝔼[\vert X\vert^{p}] = \lambda^{p}\frac{\Gamma((p+1)/r)}{\Gamma(1/r)} \lt \infty$ iff $p \gt -1$, giving $𝔼[X] = 0$, $\mathop{\mathrm{var}}\nolimits[X] = \lambda^{2}\frac{\Gamma(3/r)}{\Gamma(1/r)}$, kurtosis $\frac{\Gamma(5/r)\Gamma(1/r)}{(\Gamma(3/r))^{2}}$ (${\gt 3}$ for $0 \lt r \lt 2$, $= 3$ at $r = 2$, ${\lt 3}$ for $r \gt 2$), and MGF domain $\lbrace t \in ℝ : M _ {X}(t) \lt \infty\rbrace$ equal to $ℝ$ when $r \gt 1$, $(-1/\lambda, 1/\lambda)$ when $r = 1$, and ${\lbrace0\rbrace}$ when $0 \lt r \lt 1$.

**Note.** The book adds that the generalized exponential nests the double exponential and normal distributions. Section 3.11 Generalized Exponential Distribution. Source passage: Ch_03/Ch_03.md, lines 247-257; manuscript p. 60.

**Note (references).** (1) Box, George E. P. and George C. Tiao (1973): *Bayesian Inference in Statistical Analysis*, Addison-Wesley. · [Reprint DOI 10.1002/9781118033197](https://doi.org/10.1002/9781118033197) · [Reprint ISBN 0-471-57428-7](https://openlibrary.org/isbn/0471574287) (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html) (3) Subbotin, M. T. (1923): “On the law of frequency of error,” *Matematicheskii Sbornik*, 31, 296-301. · No DOI, ISBN or JSTOR identifier found.

---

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

---

### Definition (3.12 standard normal and scaled density notation)

**Depends on:** Definition (3.12 normal distribution)

**Statement.**
When $\mu=0$ and $\sigma^{2}=1$ it is called the **standard normal**. The standard normal density function is typically written as $\phi(x)$, and the distribution function as $\Phi(x)$.
The normal density function can be written as $\phi _ {\sigma}(x-\mu)$ where $\phi _ {\sigma}(u)=\sigma^{-1} \phi(u / \sigma)$. $\mu$ is a location parameter and $\sigma^{2}$ is a scale parameter.

**Note (addendum).** Mathematical completion: Here $\sigma = +\sqrt{\sigma^{2}} \gt 0$ denotes the positive standard deviation, $\Phi(x) = \int _ {-\infty}^{x} \phi(u)\thinspace du$ is smooth and strictly increasing onto $(0, 1)$ with $\Phi(-x) = 1 - \Phi(x)$ (`Result (5.2 standard normal symmetry)`) and $F(x \mid \mu, \sigma^{2}) = \Phi((x - \mu)/\sigma)$, and $\phi _ {\sigma}(x - \mu) = \sigma^{-1}\phi((x - \mu)/\sigma) = f(x \mid \mu, \sigma^{2})$. In standard location-scale terminology ($X = \mu + \sigma Z$ with $Z \sim \mathrm{N}(0, 1){}$), ${\sigma \gt 0}$ is the linear scale parameter (sharing the units of $X$ and $\mu$), while $\sigma^{2} \gt 0$ is the variance (squared-scale) parameter; $\Phi$ and $\phi$ directly parameterize probit binary choice and Tobit/truncated-normal conditional means (Theorem 5.8 and Theorem 5.9; companion `hansen_2022_econometrics :: Definition (25.3 probit model)`, `hansen_2022_econometrics :: Definition (27.2 Tobit regression model)`, and `hansen_2022_econometrics :: Result (27.3 censored and truncated conditional means)`).

**Note.** Section 3.12 Normal Distribution. Source passage: Ch_03/Ch_03.md, lines 273-274; manuscript p. 61.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (3.12 normal moments)

**Depends on:** Definition (3.12 normal distribution)

**Regime.** One normal variable with $\mu\in ℝ$ and $\sigma^2\gt0$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\mu \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\sigma^{2} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of normal moments, MGF, and convolution): Let $\sigma = \sqrt{\sigma^{2}} \gt 0$ and $Z = (X - \mu)/\sigma$, which has density $\phi(z) = (2\pi)^{-1/2}e^{-z^{2}/2}$. Since $𝔼\vert Z\vert = 2\int _ {0}^{\infty} z\phi(z)\thinspace dz = \sqrt{2/\pi}\left[-e^{-z^{2}/2}\right] _ {0}^{\infty} = \sqrt{2/\pi} \lt \infty$ and $z\phi(z)$ is odd, Theorem 2.16 gives $𝔼[Z] = 0$ and $𝔼[X] = \mu + \sigma 𝔼[Z] = \mu$. Integrating by parts with $u = z$ and $dv = z\phi(z)\thinspace dz = -d\phi(z)$ (using $\lim _ {\vert z\vert \to \infty} z\phi(z) = 0$) yields $𝔼[Z^{2}] = \left[-z\phi(z)\right] _ {-\infty}^{\infty} + \int _ {-\infty}^{\infty} \phi(z)\thinspace dz = 1$, so $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[(X - \mu)^{2}] = \sigma^{2}𝔼[Z^{2}] = \sigma^{2}$ (and iterating integration by parts gives $𝔼[(X - \mu)^{2k-1}] = 0$ and $𝔼[(X - \mu)^{2k}] = \frac{(2k)!}{2^{k}k!}\sigma^{2k}$, hence kurtosis ${3}$ and excess kurtosis ${0}$). For every $t \in ℝ$, completing the square gives $tx - \frac{(x-\mu)^{2}}{2\sigma^{2}} = \mu t + \frac{1}{2}\sigma^{2}t^{2} - \frac{(x - (\mu + \sigma^{2}t))^{2}}{2\sigma^{2}}$, whence $M _ {X}(t) = \exp(\mu t + \frac{1}{2}\sigma^{2}t^{2}) \lt \infty$ (Theorem 5.3; companion `hansen_2022_econometrics :: Theorem 5.1`) and $C _ {X}(t) = \exp(i\mu t - \frac{1}{2}\sigma^{2}t^{2})$ (Bass (2024, Proposition 21.41)), so independent $X _ {1} \sim \mathrm{N}(\mu _ {1}, \sigma _ {1}^{2})$ and $X _ {2} \sim \mathrm{N}(\mu _ {2}, \sigma _ {2}^{2})$ satisfy $X _ {1} + X _ {2} \sim \mathrm{N}(\mu _ {1} + \mu _ {2}, \sigma _ {1}^{2} + \sigma _ {2}^{2})$.

**Note.** Section 3.12 Normal Distribution. Source passage: Ch_03/Ch_03.md, lines 276-281; manuscript p. 61.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/ContinuousBasic.lean#L388-L395). Also: [`result_3_12_normal_moments_general`](../../../lean/Hansen_PSE/Ch03/ContinuousBasic.lean#L397-L404)

---

### Definition (3.13 Cauchy distribution)

**Depends on:** none

**Statement.**
A **Cauchy** random variable has density and distribution function

$$
    \begin{aligned}
    & f(x)=\frac{1}{\pi\left(1+x^{2}\right)}, \quad x \in ℝ \cr
    & F(x)=\frac{1}{2}+\frac{\arctan (x)}{\pi}
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Taking the principal branch $\arctan : ℝ \to (-\pi/2, \pi/2)$, which is smooth and strictly increasing with $\lim _ {x \to -\infty} \arctan(x) = -\pi/2$, $\lim _ {x \to +\infty} \arctan(x) = \pi/2$, and $\frac{d}{dx}\arctan(x) = \frac{1}{1+x^{2}}$, it follows immediately that $F(x) = \frac{1}{2} + \frac{\arctan(x)}{\pi}$ satisfies Theorem 2.2 with $F'(x) = f(x) \gt 0$ and $\int _ {-\infty}^{\infty} f(x)\thinspace dx = 1$ (Johnson, Kotz, and Balakrishnan (1994, Chapter 16)). Its quantile function is $F^{-1}(u) = \tan(\pi(u - 1/2))$ on $(0, 1)$, so $X \stackrel{d}{=} \tan(V)$ for $V \sim U[-\pi/2, \pi/2]$ (Samorodnitsky and Taqqu (1994, Proposition 1.7.1)) and $X \stackrel{d}{=} Z _ {1}/Z _ {2}$ for independent $Z _ {1}, Z _ {2} \sim \mathrm{N}(0, 1)$ ($r = 1$ in `Definition (3.14 Student t distribution)`); it is the canonical symmetric ${1}$-stable law $S _ {1}(1, 0, 0)$ with characteristic function $C _ {X}(t) = 𝔼[e^{itX}] = e^{-\vert t\vert}$ (Samorodnitsky and Taqqu (1994, Definition 1.1.6)).

**Note.** Section 3.13 Cauchy Distribution. Source passage: Ch_03/Ch_03.md, lines 295-302; manuscript p. 61.

**Note (references).** (1) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1994): *Continuous Univariate Distributions*, Volume 1, Second Edition, Wiley. · [ISBN 0-471-58495-9](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584959,descCd-description.html) (2) Samorodnitsky, G. and Taqqu, M.S. (1994). "Stable Non-Gaussian Random Processes: Stochastic Models with Infinite Variance." Stochastic Modeling. Chapman & Hall, New York. · ISBN 0-412-05171-0

---

### Result (3.13 Cauchy integer moments)

**Depends on:** Definition (3.13 Cauchy distribution), Definition (3.12 normal distribution)

**Regime.** One Cauchy variable.

**Delivers.** Tail comparison and nonexistence of positive integer moments.

**Statement.**
The density is bell-shaped but with thicker tails than the normal. An interesting feature is that it has no finite integer moments.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Cauchy tail decay and moment nonexistence): For $f(x) = \frac{1}{\pi(1+x^{2})}$, $f(-x) = f(x)$ and $f'(x) = -\frac{2x}{\pi(1+x^{2})^{2}}$ give a symmetric unimodal bell shape around ${0}$, while $f(x) \sim \frac{1}{\pi x^{2}}$ and $\lim _ {\lambda \to \infty} \lambda ℙ[X \gt \lambda] = \frac{1}{\pi}$ (Samorodnitsky and Taqqu (1994, Property 1.2.15)) decay only algebraically, so $\lim _ {\vert x\vert \to \infty} \frac{\phi _ {\sigma}(x-\mu)}{f(x)} = 0$ for every normal density $\phi _ {\sigma}(x-\mu)$. For $X$ Cauchy, the half-line integrals in Definition 2.23 satisfy $\int _ {0}^{\infty} x f(x)\thinspace dx = -\int _ {-\infty}^{0} x f(x)\thinspace dx = \lim _ {M \to \infty} \frac{1}{2\pi}\log(1 + M^{2}) = +\infty$; in Lebesgue integration, $𝔼[X]$ is therefore undefined ($\infty - \infty$, even though the symmetric Cauchy principal value $\lim _ {M \to \infty} \int _ {-M}^{M} xf(x)\thinspace dx = 0$ exists). More generally, for every real $p \ge 1$, $\vert x\vert^{p} \ge \vert x\vert$ on $\lbrace\vert x\vert \ge 1\rbrace$ gives $𝔼[\vert X\vert^{p}] \ge \frac{2}{\pi}\int _ {1}^{\infty} \frac{x}{1+x^{2}}\thinspace dx = +\infty$, so no positive integer moment $𝔼[X^{k}]$ ($k \ge 1$) is finite: odd integer moments are undefined ($\infty - \infty$), even integer moments equal $+\infty$, fractional absolute moments $𝔼[\vert X\vert^{p}] = \frac{1}{\pi}\int _ {0}^{1} u^{(1-p)/2-1}(1-u)^{(1+p)/2-1}\thinspace du = \frac{1}{\pi}\Gamma(\frac{1-p}{2})\Gamma(\frac{1+p}{2}) = \sec(\frac{\pi p}{2})$ (via $u = (1+x^{2})^{-1}$ and Euler's reflection formula) are finite if and only if $-1 \lt p \lt 1$ (Samorodnitsky and Taqqu (1994, Property 1.2.16); the ${0}$-th moment $𝔼[X^{0}] = 1$ trivially exists), and $M _ {X}(t) = +\infty$ for all $t \ne 0$. Moreover, ${1}$-stability implies that for i.i.d. Cauchy draws $X _ {1}, \dots, X _ {n}$, $\bar{X} _ {n} = \frac{1}{n}\sum _ {i=1}^{n} X _ {i} \stackrel{d}{=} X _ {1}$ (Samorodnitsky and Taqqu (1994, Property 1.2.1) and Samorodnitsky and Taqqu (1994, Corollary 1.2.9)), so the sample mean fails to concentrate as $n \to \infty$.

**Note.** Section 3.13 Cauchy Distribution. Source passage: Ch_03/Ch_03.md, lines 304-304; manuscript p. 62.

**Note (references).** (1) Samorodnitsky, G. and Taqqu, M.S. (1994). "Stable Non-Gaussian Random Processes: Stochastic Models with Infinite Variance." Stochastic Modeling. Chapman & Hall, New York. · ISBN 0-412-05171-0

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/ContinuousBasic.lean#L408-L452)

---

### Definition (3.14 Student t distribution)

**Depends on:** Definition A.20

**Statement.**
A **Student t** random variable, typically written $X \sim t _ {r}$ or $t(r)$, has density

$$
    f(x \mid r)=\frac{\Gamma\left(\frac{r+1}{2}\right)}{\sqrt{r \pi} \Gamma\left(\frac{r}{2}\right)}\left(1+\frac{x^{2}}{r}\right)^{-\left(\frac{r+1}{2}\right)}, \quad-\infty\lt x\lt\infty, \qquad (3.1)
$$

where $\Gamma(\alpha)$ is the gamma function (Definition A.20). The parameter $r$ is called the “degrees of freedom”.

**Note (addendum).** Mathematical completion: Requires real degrees of freedom $r \gt 0$ so that $\sqrt{r}$, $\Gamma(r/2)$, and $\Gamma((r+1)/2)$ are defined and positive (Gupta and Nagar (1999, Definition 4.2.1); Johnson, Kotz, and Balakrishnan (1995, Chapter 28)). To verify $\int _ {-\infty}^{\infty} f(x \mid r)\thinspace dx = 1$, use evenness and substitute $u = (1 + x^{2}/r)^{-1} \in (0, 1]$ on $[0, \infty)$ ($x = \sqrt{r}(u^{-1}-1)^{1/2}$, $dx = \frac{\sqrt{r}}{2}u^{-3/2}(1-u)^{-1/2}\thinspace du$), yielding $2\int _ {0}^{\infty} f(x \mid r)\thinspace dx = \frac{\Gamma((r+1)/2)}{\sqrt{\pi}\Gamma(r/2)}\int _ {0}^{1} u^{r/2-1}(1-u)^{1/2-1}\thinspace du = 1$ via $\Gamma(1/2) = \sqrt{\pi}$ (part 5 of Theorem A.28) and the beta–gamma identity in `Definition (3.20 beta distribution and beta function)` (at $r = 1$, $f(x \mid 1) = \frac{1}{\pi(1+x^{2})}$ recovers `Definition (3.13 Cauchy distribution)`). Furthermore, if $Z \sim \mathrm{N}(0, 1)$ and $Q \sim \chi _ {r}^{2}$ are independent (Gupta and Nagar (1999, Theorem 4.2.1); companion `hansen_2022_econometrics :: Theorem 5.3`), the diffeomorphism $(T, W) = (Z/\sqrt{Q/r}, Q) : ℝ \times (0, \infty) \to ℝ \times (0, \infty)$ has inverse $(z, q) = (t\sqrt{w/r}, w)$ with Jacobian determinant $\sqrt{w/r} \gt 0$ (Theorem 4.24); integrating out $w \in (0, \infty)$ by Tonelli's Theorem (Theorem A.23) and part 3 of Theorem A.28 gives $f _ {T}(t) = \int _ {0}^{\infty} \frac{1}{\sqrt{2\pi}}e^{-t^{2}w/(2r)}\frac{w^{r/2-1}e^{-w/2}}{2^{r/2}\Gamma(r/2)}\sqrt{\frac{w}{r}}\thinspace dw = \frac{1}{\sqrt{r\pi}\thinspace2^{(r+1)/2}\Gamma(r/2)}\int _ {0}^{\infty} w^{(r+1)/2-1}e^{-w(1+t^{2}/r)/2}\thinspace dw = f(t \mid r)$, proving $Z/\sqrt{Q/r} \sim t _ {r}$ (used for exact OLS $t$-ratios in companion `hansen_2022_econometrics :: Definition (5.9 t-ratio)` and `hansen_2022_econometrics :: Theorem 5.8`).

**Note.** Section 3.14 identifies the Cauchy distribution as the case with one degree of freedom. Section 3.14 Student t Distribution. Source passage: Ch_03/Ch_03.md, lines 310-316; manuscript p. 62.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html)

---

### Result (3.14 Student t moments)

**Depends on:** Definition (3.14 Student t distribution)

**Regime.** One Student $t _ r$ variable. The stated mean requires $r\gt1$ and the variance requires $r\gt2$.

**Delivers.** Mean, variance and threshold for finite moments.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =0 \quad \text { if } r\gt1 \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\frac{r}{r-2} \quad \text { if } r\gt2 .
    \end{aligned}
$$

The $t$ distribution has the property that moments below $r$ are finite. Moments greater than or equal to $r$ are undefined.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Student $t$ moments and moment threshold): Fix $r \gt 0$ and real $p \in ℝ$. Since $\vert x\vert^{p}f(x \mid r) \sim f(0 \mid r)\vert x\vert^{p}$ as $x \to 0$ and $\vert x\vert^{p}f(x \mid r) \sim c _ {r}\vert x\vert^{p-r-1}$ as $\vert x\vert \to \infty$, $𝔼[\vert X\vert^{p}] \lt \infty$ if and only if $p \gt -1$ and $p - r - 1 \lt -1$, i.e., $-1 \lt p \lt r$. For $-1 \lt p \lt r$, substituting $u = (1 + x^{2}/r)^{-1}$ on $(0, \infty)$ yields $𝔼[\vert X\vert^{p}] = \frac{r^{p/2}\Gamma((r+1)/2)}{\sqrt{\pi}\Gamma(r/2)}\int _ {0}^{1} u^{(r-p)/2-1}(1-u)^{(p+1)/2-1}\thinspace du = \frac{r^{p/2}\Gamma((p+1)/2)\Gamma((r-p)/2)}{\sqrt{\pi}\Gamma(r/2)} \lt \infty$ via `Definition (3.20 beta distribution and beta function)`. When $r \gt 1$, $p = 1 \lt r$ gives $𝔼\vert X\vert = \frac{\sqrt{r}\thinspace\Gamma((r-1)/2)}{\sqrt{\pi}\thinspace\Gamma(r/2)} \lt \infty$, so Theorem 2.16 yields $𝔼[X] = 0$ (whereas for $0 \lt r \le 1$, both half-line integrals in Definition 2.23 equal $+\infty$ and $𝔼[X]$ is undefined). When $r \gt 2$, $p = 2 \lt r$ together with $\Gamma(3/2) = \frac{\sqrt{\pi}}{2}$ and $\Gamma(r/2) = \frac{r-2}{2}\Gamma((r-2)/2)$ (parts 2 and 5 of Theorem A.28) yields $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[X^{2}] = \frac{r(\sqrt{\pi}/2)\Gamma((r-2)/2)}{\sqrt{\pi}((r-2)/2)\Gamma((r-2)/2)} = \frac{r}{r-2}$ (Gupta and Nagar (1999, Theorem 4.3.1); similarly, for $r \gt 4$, $𝔼[X^{4}] = \frac{3r^{2}}{(r-2)(r-4)}$ gives kurtosis $3 + \frac{6}{r-4}$ and excess kurtosis $\frac{6}{r-4}$). For integers $k \ge r$, odd moments $𝔼[X^{k}]$ are undefined ($\infty - \infty$) while even moments $𝔼[X^{k}]$ (including $\mathop{\mathrm{var}}\nolimits[X]$ for $1 \lt r \le 2$) equal $+\infty$; consequently, $M _ {X}(t) = +\infty$ for all $t \ne 0$.

**Note.** Section 3.14 Student t Distribution. Source passage: Ch_03/Ch_03.md, lines 319-326; manuscript p. 62.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L489-L500). Also: [`result_3_14_student_t_moments_part1`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L411-L429), [`result_3_14_student_t_moments_part2`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L431-L487), [`result_3_14_student_t_moments_part3`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L279-L409), [`result_3_14_student_t_moments_part3_neg`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L1478-L1487), [`result_3_14_student_t_moments_part3_iff`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L1489-L1499)

---

### Theorem 3.1

**Depends on:** Definition (3.14 Student t distribution), Definition (3.12 standard normal and scaled density notation), Theorem A.28, Theorem A.7

**Regime.** Student $t _ r$ density evaluated at $x$ as $r\to\infty$.

**Delivers.** Pointwise convergence to the standard normal density.

**Statement.**
**Theorem 3.1** As $r \rightarrow \infty, f(x \mid r) \rightarrow \phi(x)$.

**Proof.**
Theorem A.28.6 states

$$
    \lim _ {n \rightarrow \infty} \frac{\Gamma(n+x)}{\Gamma(n) n^{x}}=1 .
$$

Setting $n=r / 2$ and $x=1 / 2$ we find

$$
    \lim _ {r \rightarrow \infty} \frac{\Gamma\left(\frac{r+1}{2}\right)}{\sqrt{r \pi} \Gamma\left(\frac{r}{2}\right)}=\frac{1}{\sqrt{2 \pi}} .
$$

Using the definition of the exponential function (see Appendix A.4)

$$
    \lim _ {r \rightarrow \infty}\left(1+\frac{x^{2}}{r}\right)^{r}=\exp \left(x^{2}\right) .
$$

Taking the square root we obtain

$$
    \lim _ {r \rightarrow \infty}\left(1+\frac{x^{2}}{r}\right)^{r / 2}=\exp \left(\frac{x^{2}}{2}\right) . \qquad (3.5)
$$

Furthermore,

$$
    \lim _ {r \rightarrow \infty}\left(1+\frac{x^{2}}{r}\right)^{\frac{1}{2}}=1 .
$$

Together

$$
    \lim _ {r \rightarrow \infty} \frac{\Gamma\left(\frac{r+1}{2}\right)}{\sqrt{r \pi} \Gamma\left(\frac{r}{2}\right)}\left(1+\frac{x^{2}}{r}\right)^{-\left(\frac{r+1}{2}\right)}=\frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{x^{2}}{2}\right)=\phi(x) .
$$

**Note (addendum).** Mathematical completion: Two refinements make the proof rigorous for real $r \to +\infty$ (cf. Gupta and Nagar (1999, Theorem 4.3.4)): (1) Part 6 of Theorem A.28 is stated for $n \to \infty$ (and reuses the symbol $x$, shadowing the density argument $x \in ℝ$), whereas $y = r/2$ need not be an integer; applying Stirling's Approximation (part 8 of Theorem A.28, $\Gamma(y+1) = y\Gamma(y) = \sqrt{2\pi y}(y/e)^{y}(1 + O(y^{-1}))$ as real $y \to +\infty$) gives $\frac{\Gamma(y + a)}{\Gamma(y)y^{a}} = \frac{y}{y+a}(1 + \frac{a}{y})^{y+a+1/2}e^{-a}(1 + O(y^{-1})) \to 1$ for every fixed $a \in ℝ$, so at $y = r/2$ and $a = 1/2$, $\frac{\Gamma((r+1)/2)}{\sqrt{r\pi}\Gamma(r/2)} = \frac{1}{\sqrt{2\pi}}\frac{\Gamma(r/2 + 1/2)}{\Gamma(r/2)(r/2)^{1/2}} \to \frac{1}{\sqrt{2\pi}}$. (2) Similarly, part 2 of Theorem A.7 is stated along integers $n \to \infty$, while for real $r \to +\infty$ and any fixed $x \in ℝ$, continuity of $\exp$ and $\lim _ {u \to 0}\frac{\log(1+u)}{u} = 1$ give $(1 + x^{2}/r)^{r/2} = \exp(\frac{r}{2}\log(1 + x^{2}/r)) \to \exp(x^{2}/2) \gt 0$, whence $(1 + x^{2}/r)^{-(r+1)/2} \to \exp(-x^{2}/2)$. Finally, since $f(\cdot \mid r)$ and $\phi$ are nonnegative densities integrating to ${1}$, writing $\vert f - \phi\vert = 2(\phi - f) _ {+} - (\phi - f)$ with $0 \le (\phi - f(\cdot \mid r)) _ {+} \le \phi \in L^{1}(ℝ)$ and applying Dominated Convergence (Theorem A.26; Bass (2024, Theorem 7.9); Scheffé (1947)) yields $\int _ {-\infty}^{\infty} \vert f(x \mid r) - \phi(x)\vert\thinspace dx \to 0$, $\sup _ {x \in ℝ} \vert F _ {r}(x) - \Phi(x)\vert \to 0$, and $T _ {r} \xrightarrow{d} \mathrm{N}(0, 1)$.

**Note.** Section 3.14 Student t Distribution. Source passage: Ch_03/Ch_03.md, lines 330-330; proof lines 660-696; manuscript p. 62.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (3) Scheffé, Henry (1947): “A useful convergence theorem for probability distributions,” *The Annals of Mathematical Statistics*, 18, 434-438. · [DOI 10.1214/aoms/1177730390](https://doi.org/10.1214/aoms/1177730390)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L502-L559)

---

### Definition (3.14 scaled Student t distribution)

**Depends on:** Definition (3.14 Student t distribution)

**Statement.**
A **scaled student t random variable** has density

$$
    f(x \mid r, v)=\frac{\Gamma\left(\frac{r+1}{2}\right)}{\sqrt{r \pi v} \Gamma\left(\frac{r}{2}\right)}\left(1+\frac{x^{2}}{r v}\right)^{-\left(\frac{r+1}{2}\right)}, \quad-\infty\lt x\lt\infty,
$$

where $v$ is a scale parameter.

**Note (addendum).** Mathematical completion: Requires $r \gt 0$ and $v \gt 0$. If $T \sim t _ {r}$ has density (3.1) of `Definition (3.14 Student t distribution)` and $X = \sqrt{v}\thinspace T$, the linear change of variables $t = x/\sqrt{v}$ ($dt = v^{-1/2}\thinspace dx$, Theorem 2.4; Gupta and Nagar (1999, Theorem 4.3.5)) yields $f _ {X}(x) = v^{-1/2}f(x/\sqrt{v} \mid r) = f(x \mid r, v)$, confirming $\int _ {-\infty}^{\infty} f(x \mid r, v)\thinspace dx = 1$; note that $v \gt 0$ is a squared-scale parameter (while $\sqrt{v}$ is the linear scale parameter, and adding location $\mu \in ℝ$ gives the Bayesian normal-gamma marginal $\mu + \sqrt{v}\thinspace T$ in `Result (16.6 scaled t marginal)`).

**Note.** Section 3.14 Student t Distribution. Source passage: Ch_03/Ch_03.md, lines 334-340; manuscript p. 62.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

---

### Result (3.14 scaled Student t variance)

**Depends on:** Definition (3.14 scaled Student t distribution)

**Regime.** One scaled Student $t$ variable with scale $v$. Section 3.14 gives $r\gt2$ for the existence of the Student variance.

**Delivers.** Variance in the scaled parameterization.

**Statement.**
The variance of the scaled student $t$ is $v r /(r-2)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of scaled Student $t$ moments): Requires $v \gt 0$ together with $r \gt 1$ for a finite mean and $r \gt 2$ for a finite variance (for $0 \lt r \le 1$, $𝔼[X]$ is undefined as $\infty - \infty$, and for $1 \lt r \le 2$, $\mathop{\mathrm{var}}\nolimits[X] = +\infty$). Representing $X = \sqrt{v}\thinspace T$ with $T \sim t _ {r}$ as in `Definition (3.14 scaled Student t distribution)`, `Result (3.14 Student t moments)` and Gupta and Nagar (1999, Theorem 4.3.1) give $𝔼[X] = \sqrt{v}\thinspace 𝔼[T] = 0$ for $r \gt 1$ and $\mathop{\mathrm{var}}\nolimits[X] = (\sqrt{v})^{2}\mathop{\mathrm{var}}\nolimits[T] = \frac{vr}{r-2}$ for $r \gt 2$ (converging to $v$ as $r \to \infty$, while $M _ {X}(t) = +\infty$ for all $t \ne 0$; cf. `Example (11.8 scaled student t)`).

**Note.** Section 3.14 Student t Distribution. Source passage: Ch_03/Ch_03.md, lines 341-341; manuscript p. 62.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L561-L574). Also: [`scaledStudentT_eq_withDensity`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L597-L639), [`result_3_14_scaled_student_t_variance_density`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L641-L648), [`result_3_14_scaled_student_t_variance_measure`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L587-L595)

---

### Definition (3.15 logistic distribution)

**Depends on:** none

**Statement.**
A **Logistic** random variable has density and distribution function

$$
    \begin{aligned}
    F(x) & =\frac{1}{1+e^{-x}}, \quad x \in ℝ \cr
    f(x) & =F(x)(1-F(x)) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Because $x \mapsto e^{-x}$ is smooth, strictly positive, and strictly decreasing on $ℝ$ with $\lim _ {x \to -\infty} e^{-x} = +\infty$ and $\lim _ {x \to +\infty} e^{-x} = 0$, $F(x) = (1 + e^{-x})^{-1} \in (0, 1)$ satisfies Theorem 2.2 with smooth strictly positive derivative $F'(x) = \frac{e^{-x}}{(1+e^{-x})^{2}} = F(x)(1 - F(x)) = \frac{1}{4}\mathop{\mathrm{sech}}\nolimits^{2}(x/2) = f(x) \gt 0$, so $\int _ {-\infty}^{\infty} f(x)\thinspace dx = 1$, and $1 - F(x) = (1 + e^{x})^{-1} = F(-x)$ implies $f(-x) = f(x)$ (Johnson, Kotz, and Balakrishnan (1995, Chapter 23)). Moreover, $\frac{d^{2}}{dx^{2}}\log f(x) = -2f(x) \lt 0$ everywhere, so $f$ is strictly log-concave, underpinning global log-likelihood concavity in companion `hansen_2022_econometrics :: Definition (25.3 logit model)` and `hansen_2022_econometrics :: Result (25.5 global concavity of probit and logit log-likelihoods)`.

**Note.** Section 3.15 Logistic Distribution. Source passage: Ch_03/Ch_03.md, lines 347-354; manuscript p. 62.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html)

---

### Result (3.15 logistic moments)

**Depends on:** Definition (3.15 logistic distribution)

**Regime.** One logistic variable with the distribution function given in Section 3.15.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =0 \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\pi^{2} / 3 .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of logistic moments and MGF): Since $0 \lt f(x) = \frac{e^{-\vert x\vert}}{(1 + e^{-\vert x\vert})^{2}} \le e^{-\vert x\vert}$ for all $x \in ℝ$, $𝔼[\vert X\vert^{p}] \le 2\int _ {0}^{\infty} x^{p}e^{-x}\thinspace dx = 2\Gamma(p+1) \lt \infty$ for all $p \gt -1$; by Theorem 2.16, $𝔼[X] = 0$. Integrating by parts on $(0, \infty)$ with $dv = f(x)\thinspace dx = -d(1 - F(x))$ (where $1 - F(x) = \frac{e^{-x}}{1+e^{-x}}$ and $\lim _ {x \to \infty} x^{2}(1 - F(x)) = 0$) gives $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[X^{2}] = 2\int _ {0}^{\infty} x^{2}f(x)\thinspace dx = 4\int _ {0}^{\infty} \frac{xe^{-x}}{1+e^{-x}}\thinspace dx$. For $x \gt 0$, the partial sums $S _ {N}(x) = \sum _ {n=1}^{N} (-1)^{n-1}xe^{-nx} = x\frac{e^{-x} - (-1)^{N}e^{-(N+1)x}}{1+e^{-x}}$ satisfy $\vert S _ {N}(x)\vert \le 2xe^{-x} \in L^{1}(0, \infty)$, so Dominated Convergence (Theorem A.26; Bass (2024, Theorem 7.9)) and the alternating Basel sum $\sum _ {n=1}^{\infty} \frac{(-1)^{n-1}}{n^{2}} = (1 - \frac{2}{4})\sum _ {n=1}^{\infty} \frac{1}{n^{2}} = \frac{1}{2}\cdot\frac{\pi^{2}}{6} = \frac{\pi^{2}}{12}$ yield $\mathop{\mathrm{var}}\nolimits[X] = 4\sum _ {n=1}^{\infty} (-1)^{n-1}\int _ {0}^{\infty} xe^{-nx}\thinspace dx = 4\sum _ {n=1}^{\infty} \frac{(-1)^{n-1}}{n^{2}} = \frac{\pi^{2}}{3}$. Substituting $u = F(x) \in (0, 1)$ ($e^{x} = \frac{u}{1-u}$, $f(x)\thinspace dx = du$) in Definition 2.21 gives $M _ {X}(t) = \int _ {0}^{1} u^{(1+t)-1}(1-u)^{(1-t)-1}\thinspace du$, which is finite if and only if $\vert t\vert \lt 1$, where `Definition (3.20 beta distribution and beta function)` and Euler's reflection formula yield $M _ {X}(t) = B(1+t, 1-t) = \Gamma(1+t)\Gamma(1-t) = \frac{\pi t}{\sin(\pi t)} = 1 + \frac{\pi^{2}}{6}t^{2} + \frac{7\pi^{4}}{360}t^{4} + O(t^{6})$ (${1}$ at $t = 0$, confirming $\mathop{\mathrm{var}}\nolimits[X] = \frac{\pi^{2}}{3}$ and kurtosis $\frac{21}{5} = 4.2$, excess kurtosis ${1.2}$ by Theorem 2.17; Johnson, Kotz, and Balakrishnan (1995, Chapter 23)), and $M _ {X}(t) = +\infty$ for $\vert t\vert \ge 1$.

**Note.** Section 3.15 Logistic Distribution. Source passage: Ch_03/Ch_03.md, lines 358-363; manuscript p. 62.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L881-L1137)

---

### Result (3.15 logistic transformations)

**Depends on:** Definition (3.15 logistic distribution), Definition (3.9 exponential distribution), Definition (3.8 uniform distribution)

**Regime.** Independent unit-scale exponential variables in the first construction and one uniform variable on the unit interval in the second.

**Delivers.** Two representations of the logistic distribution.

**Statement.**
If $U _ {1}$ and $U _ {1}$ are independent exponential(1) then $X=\log U _ {1}-\log U _ {2}$ is Logistic. If $U \sim U[0,1]$ then $X=\log (U /(1-U)$ is Logistic.

**Proof.** Not proved in source.

**Note (printed slip).** The hypothesis is printed as “If $U _ 1$ and $U _ 1$ are independent exponential(1)”. Read $U _ 1$ and $U _ 2$, the two variables in $X=\log U _ 1-\log U _ 2$.

**Note (addendum).** Mathematical completion (omitted proof of logistic representations): (1) Let $U _ {1}, U _ {2}$ be independent $\mathop{\mathrm{exponential}}\nolimits(1)$ variables (`Definition (3.9 exponential distribution)`); since $ℙ[U _ {1} \gt 0, U _ {2} \gt 0] = 1$, $X = \log U _ {1} - \log U _ {2} = \log(U _ {1}/U _ {2})$ is finite almost surely. By Fubini's Theorem (Theorem A.23; Bass (2024, Theorem 11.3)) and $ℙ[U _ {1} \le y] = 1 - e^{-y}$ ($y \gt 0$), for every $x \in ℝ$ we have $ℙ[X \le x] = ℙ[U _ {1} \le e^{x}U _ {2}] = \int _ {0}^{\infty} (1 - e^{-e^{x}u _ {2}})e^{-u _ {2}}\thinspace du _ {2} = 1 - \int _ {0}^{\infty} e^{-(1+e^{x})u _ {2}}\thinspace du _ {2} = 1 - \frac{1}{1+e^{x}} = \frac{1}{1+e^{-x}}$. (2) If $U \sim U[0, 1]$ (`Definition (3.8 uniform distribution)`), then $U \in (0, 1)$ almost surely, so $X = \log(U/(1-U))$ (correcting the missing closing parenthesis in $\log(U/(1-U){}$) is well-defined almost surely; since the logit map $u \mapsto \log(u/(1-u))$ (`Example (12.9 log variance and logit)`) is strictly increasing from $(0, 1)$ onto $ℝ$ with inverse $u = (1 + e^{-x})^{-1} \in (0, 1)$, $ℙ[X \le x] = ℙ[U \le (1 + e^{-x})^{-1}] = \frac{1}{1+e^{-x}}$ for all $x \in ℝ$.

**Note.** Section 3.15 Logistic Distribution. Source passage: Ch_03/Ch_03.md, lines 365-365; manuscript p. 63.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L1367-L1377)

---

### Definition (3.16 chi-square distribution)

**Depends on:** Definition A.20

**Statement.**
A **Chi-Square** random variable, written $Q \sim \chi _ {r}^{2}$ or $\chi^{2}(r)$, has density

$$
    \begin{aligned}
    f(x \mid r) & =\frac{1}{2^{r / 2} \Gamma(r / 2)} x^{r / 2-1} \exp (-x / 2), \quad x \geq 0 \qquad (3.2)\cr
    r & \gt0,
    \end{aligned}
$$

where $\Gamma(\alpha)$ is the gamma function (Definition A.20).

**Note (addendum).** Mathematical completion: Although (3.2) is printed on $x \ge 0$, when $0 \lt r \lt 2$ the factor $x^{r/2-1}$ diverges to $+\infty$ as $x \downarrow 0$ and is undefined at $x = 0$ (while at $r = 2$, $f(0 \mid 2) = 1/2$ requires $0^{0} = 1$); defining $f(x \mid r)$ on $(0, \infty)$ and ${0}$ on $(-\infty, 0]$ specifies the same Lebesgue-absolutely-continuous probability measure for all $r \gt 0$ (univariate Wishart $W _ {1}(r, 1)$ in Gupta and Nagar (1999, Theorem 3.2.2); Johnson, Kotz, and Balakrishnan (1994, Chapter 18)). Substituting $t = x/2$ ($dx = 2\thinspace dt$) and applying Definition A.20 gives $\int _ {0}^{\infty} f(x \mid r)\thinspace dx = \frac{1}{\Gamma(r/2)}\int _ {0}^{\infty} t^{r/2-1}e^{-t}\thinspace dt = 1$. For integer $r \ge 1$ and independent $Z _ {1}, \dots, Z _ {r} \sim \mathrm{N}(0, 1)$, `Result (2.12 density of a squared variable)` ($ℙ[Z _ {1}^{2} \le x] = 2\Phi(\sqrt{x}) - 1$ for $x \gt 0$) differentiates to $x^{-1/2}\phi(\sqrt{x}) = (2\pi x)^{-1/2}e^{-x/2} = f(x \mid 1)$ via $\Gamma(1/2) = \sqrt{\pi}$ (part 5 of Theorem A.28), and MGF multiplication via Theorem 3.2 yields $\sum _ {i=1}^{r} Z _ {i}^{2} \sim \chi _ {r}^{2}$ (Theorem 5.18; companion `hansen_2022_econometrics :: Theorem 5.5` and `hansen_2022_econometrics :: Theorem 5.7`).

**Note.** Section 3.16 Chi-Square Distribution. Source passage: Ch_03/Ch_03.md, lines 371-380; manuscript p. 63.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1994): *Continuous Univariate Distributions*, Volume 1, Second Edition, Wiley. · [ISBN 0-471-58495-9](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584959,descCd-description.html)

---

### Result (3.16 chi-square moments)

**Depends on:** Definition (3.16 chi-square distribution)

**Regime.** One chi-square variable with $r\gt0$ degrees of freedom.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =r \cr
    \mathop{\mathrm{var}}\nolimits[X] & =2 r .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of chi-square moments): For $X \sim \chi _ {r}^{2}$ ($r \gt 0$) and real $p \in ℝ$, substituting $t = x/2$ ($dx = 2\thinspace dt$) in (3.2) and applying Definition A.20 shows that $𝔼[X^{p}] = \frac{2^{p}}{\Gamma(r/2)}\int _ {0}^{\infty} t^{(r/2 + p) - 1}e^{-t}\thinspace dt$ is finite if and only if $p \gt -r/2$, where $𝔼[X^{p}] = \frac{2^{p}\Gamma(r/2 + p)}{\Gamma(r/2)}$ (part (ii) of Gupta and Nagar (1999, Theorem 3.3.22) at dimension ${1}$ for integer $r$; $𝔼[X^{p}] = +\infty$ for $p \le -r/2$). Applying $\Gamma(y+1) = y\Gamma(y)$ (part 2 of Theorem A.28) at $p = 1$ gives $𝔼[X] = \frac{2\Gamma(r/2 + 1)}{\Gamma(r/2)} = r$, and at $p = 2$ gives $𝔼[X^{2}] = \frac{4\Gamma(r/2 + 2)}{\Gamma(r/2)} = 4(\frac{r}{2} + 1)\frac{r}{2} = r(r+2)$, so $\mathop{\mathrm{var}}\nolimits[X] = r(r+2) - r^{2} = 2r$ (with skewness $\sqrt{8/r}$ and excess kurtosis ${12}/r$).

**Note.** Section 3.16 Chi-Square Distribution. Source passage: Ch_03/Ch_03.md, lines 382-387; manuscript p. 63.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L30-L50). Also: [`result_3_16_chi_square_moments_hasLaw`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L52-L59)

---

### Result (3.16 exponential special case of chi-square)

**Depends on:** Definition (3.16 chi-square distribution), Definition (3.9 exponential distribution)

**Regime.** Two degrees of freedom.

**Delivers.** Identification with the exponential distribution of scale two.

**Statement.**
The chi-square specializes to the exponential with $\lambda=2$ when $r=2$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $r = 2$ special case): Evaluating (3.2) at $r = 2$ and applying $\Gamma(1) = 1$ (part 4 of Theorem A.28) gives $f(x \mid 2) = \frac{1}{2^{1}\Gamma(1)}x^{0}\exp(-x/2) = \frac{1}{2}\exp(-x/2)$ for $x \gt 0$ (and ${1}/2$ at $x = 0$ under $0^{0} = 1$), which is identical to the $\mathop{\mathrm{exponential}}\nolimits(\lambda)$ density of `Definition (3.9 exponential distribution)` with scale $\lambda = 2$ (geometrically, for independent $Z _ {1}, Z _ {2} \sim \mathrm{N}(0, 1)$, the squared polar radius $R^{2} = Z _ {1}^{2} + Z _ {2}^{2} \sim \chi _ {2}^{2} = \mathop{\mathrm{exponential}}\nolimits(2)$, cf. Theorem A.27).

**Note.** Section 3.16 Chi-Square Distribution. Source passage: Ch_03/Ch_03.md, lines 389-389; manuscript p. 63.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L61-L68)

---

### Theorem 3.2

**Depends on:** Definition (3.16 chi-square distribution), Theorem A.28, Definition 2.21

**Regime.** One $\chi^2 _ r$ variable with $r\gt0$.

**Delivers.** Closed form for the chi-square moment generating function.

**Statement.**
**Theorem 3.2** The moment generating function of $Q \sim \chi _ {r}^{2}$ is $M(t)=(1-2 t)^{-r / 2}$.

**Referenced equations:**

$$
    \begin{aligned}
    f(x \mid r) & =\frac{1}{2^{r / 2} \Gamma(r / 2)} x^{r / 2-1} \exp (-x / 2), \quad x \geq 0 \qquad (3.2)\cr
    r & \gt0,
    \end{aligned}
$$

**Proof.**
The MGF of the density (3.2) is

$$
    \begin{aligned}
    \int _ {0}^{\infty} \exp (t q) f(q) d q & =\int _ {0}^{\infty} \exp (t q) \frac{1}{\Gamma\left(\frac{r}{2}\right) 2^{r / 2}} q^{r / 2-1} \exp (-q / 2) d q \cr
    & =\int _ {0}^{\infty} \frac{1}{\Gamma\left(\frac{r}{2}\right) 2^{r / 2}} q^{r / 2-1} \exp (-q(1 / 2-t)) d q \cr
    & =\frac{1}{\Gamma\left(\frac{r}{2}\right) 2^{r / 2}}(1 / 2-t)^{-r / 2} \Gamma\left(\frac{r}{2}\right) \cr
    & =(1-2 t)^{-r / 2}, \qquad (3.6)
    \end{aligned}
$$

the third equality using Theorem A.28.3.

**Note (addendum).** Mathematical completion: The theorem statement omits the essential domain restriction $t \lt 1/2$ (along with $r \gt 0$). In the third equality of the proof, part 3 of Theorem A.28 ($\int _ {0}^{\infty} q^{x-1}e^{-\beta q}\thinspace dq = \beta^{-x}\Gamma(x)$, correcting the misprinted exponent $\beta^{-\alpha}$ in Theorem A.28) requires a strictly positive rate $\beta = 1/2 - t \gt 0$, i.e., $t \lt 1/2$. When $t \ge 1/2$, $\exp(-q(1/2 - t)) = \exp(q(t - 1/2)) \ge 1$ for all $q \gt 0$, so $𝔼[e^{tQ}] \ge \frac{1}{2^{r/2}\Gamma(r/2)}\int _ {1}^{\infty} q^{r/2-1}\thinspace dq = +\infty$ for every $r \gt 0$ (moreover, for $t \gt 1/2$ and $r = 1$, $(1 - 2t)^{-1/2}$ is not even real-valued, whereas the characteristic function $C _ {Q}(t) = (1 - 2i t)^{-r/2}$ in Definition 2.22 exists for all $t \in ℝ$). On $t \lt 1/2$, Theorem 3.2 and `Result (2.23 MGF characterizes the distribution)` immediately imply additive closure: for independent $Q _ {1} \sim \chi _ {r _ {1}}^{2}$ and $Q _ {2} \sim \chi _ {r _ {2}}^{2}$, $M _ {Q _ {1}+Q _ {2}}(t) = (1 - 2t)^{-(r _ {1}+r _ {2})/2}$, so $Q _ {1} + Q _ {2} \sim \chi _ {r _ {1}+r _ {2}}^{2}$.

**Note.** The formula holds for $t\lt1/2$, where the integral in the proof converges. Section 3.16 Chi-Square Distribution. Source passage: Ch_03/Ch_03.md, lines 394-394; proof lines 698-709; manuscript p. 63.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L70-L85). Also: [`theorem_3_2_not_integrable`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L95-L131), [`theorem_3_2_hasLaw`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L87-L93)

---

### Theorem 3.3

**Depends on:** Definition (3.16 chi-square distribution), Exercise 3.8

**Regime.** One $\chi^2 _ r$ variable with $r\ge 2$ as printed.

**Delivers.** First inverse moment of a chi-square variable.

**Statement.**
**Theorem 3.3** If $Q \sim \chi _ {r}^{2}$ with $r \geq 2$ then $𝔼\left[\frac{1}{Q}\right]=\frac{1}{r-2}$.

**Proof.** Not proved in source. The book says: "An interesting calculation (see Exercise 3.8) reveals the inverse moment."

**Note (printed slip).** The statement prints $r\ge 2$. The finite inverse moment requires $r\gt2$, since at $r=2$ the expectation diverges and the displayed denominator is zero.

**Note (addendum).** Mathematical completion (omitted proof of inverse chi-square moment): Assume strict inequality $r \gt 2$ (correcting the printed $r \ge 2$). Since $ℙ[Q \gt 0] = 1$, ${1}/Q$ is finite almost surely. Because $r/2 \gt 1$, part 2 of Theorem A.28 gives $\Gamma(r/2) = (\frac{r}{2} - 1)\Gamma(\frac{r-2}{2}) = \frac{r-2}{2}\Gamma(\frac{r-2}{2})$. Hence for every $x \gt 0$, $x^{-1}f(x \mid r) = \frac{x^{(r-2)/2 - 1}\exp(-x/2)}{2 \cdot 2^{(r-2)/2}\frac{r-2}{2}\Gamma((r-2)/2)} = \frac{1}{r-2}f(x \mid r-2)$. Integrating over $(0, \infty)$ yields $𝔼[1/Q] = \int _ {0}^{\infty} x^{-1}f(x \mid r)\thinspace dx = \frac{1}{r-2}\int _ {0}^{\infty} f(x \mid r-2)\thinspace dx = \frac{1}{r-2}$ because $f(\cdot \mid r-2)$ is a valid $\chi _ {r-2}^{2}$ density for $r - 2 \gt 0$ (iterating gives $𝔼[Q^{-k}] = \prod _ {j=1}^{k} \frac{1}{r - 2j}$ iff $r \gt 2k$). Conversely, when $0 \lt r \le 2$, $r/2 - 2 \le -1$ and $e^{-x/2} \ge e^{-1/2}$ on $(0, 1]$, so $𝔼[1/Q] \ge \frac{e^{-1/2}}{2^{r/2}\Gamma(r/2)}\int _ {0}^{1} x^{-1}\thinspace dx = +\infty$. This $r \gt 2$ threshold (corresponding to dimension $p \ge 3$ when $r = p$) drives James–Stein shrinkage dominance in `Result (15.9 inverse central chi-square moment)` and post-selection / Mallows risk bounds in companion `hansen_2022_econometrics :: Theorem 28.12`.

**Note.** The book defers the proof to Exercise 3.8, which is marked UNVERIFIED (an exercise posed without a solution). Section 3.16 Chi-Square Distribution. Source passage: Ch_03/Ch_03.md, lines 400-400; manuscript p. 63.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L133-L226). Also: [`theorem_3_3_not_integrable`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L228-L275)

---

### Definition (3.17 gamma distribution)

**Depends on:** Definition A.20

**Statement.**
A **Gamma** random variable has density

$$
    \begin{aligned}
    f(x \mid \alpha, \beta) & =\frac{\beta^{\alpha}}{\Gamma(\alpha)} x^{\alpha-1} \exp (-x \beta), \quad x \geq 0 \cr
    \alpha & \gt0 \cr
    \beta & \gt0,
    \end{aligned}
$$

where $\Gamma(\alpha)$ is the gamma function (Definition A.20).

**Note (printed slip).** The text after the density calls $\beta$ a scale parameter. In the printed density, with $\exp(-x\beta)$ and mean $\alpha/\beta$, $\beta$ is a rate (inverse scale) parameter; the scale is $1/\beta$.

**Note (addendum).** Mathematical completion: When ${0 \lt \alpha \lt 1}$, $x^{\alpha-1} \to +\infty$ as $x \downarrow 0$ and is undefined at $x = 0$ (while $\alpha = 1$ requires $0^{0} = 1$ at $x = 0$), so $f(x \mid \alpha, \beta)$ is canonically supported on $(0, \infty)$ with $f(x \mid \alpha, \beta) = 0$ for $x \le 0$ (unimodal with mode $(\alpha - 1)/\beta$ for ${\alpha \gt 1}$ and log-concave for ${\alpha \ge 1}$, strictly so for ${\alpha \gt 1}$; Jørgensen (1982, Result (named special cases of the GIG law)) and Jørgensen (1982, Result (Eq. 2.6)); Johnson, Kotz, and Balakrishnan (1994, Chapter 17)). For all ${\alpha \gt 0}$ and ${\beta \gt 0}$, part 3 of Theorem A.28 gives $\int _ {0}^{\infty} f(x \mid \alpha, \beta)\thinspace dx = \frac{\beta^{\alpha}}{\Gamma(\alpha)}\int _ {0}^{\infty} x^{\alpha-1}\exp(-\beta x)\thinspace dx = \frac{\beta^{\alpha}}{\Gamma(\alpha)}\beta^{-\alpha}\Gamma(\alpha) = 1$. **Parameterization warning across chapters:** In this chapter, `Example (11.8 gamma)`, `Definition (16.6 normal-gamma distribution)`, `Example (16.7 Gamma)`, and companion `hansen_2022_econometrics :: Definition (26.11 negative binomial regression model)`, ${\beta \gt 0}$ enters as $\exp(-x\beta)$ and is therefore a **rate** (inverse-scale) parameter (despite the prose calling $\beta$ a scale parameter), whereas `Example (12.2 gamma likelihood derivatives)` and `Example (12.8 concentrated gamma likelihood)` switch to the **shape-scale** density $\frac{1}{\Gamma(\alpha)\beta _ {\mathrm{scale}}^{\alpha}}x^{\alpha-1}\exp(-x/\beta _ {\mathrm{scale}})$ with $\beta _ {\mathrm{scale}} = 1/\beta$.

**Note.** Section 3.17 Gamma Distribution. Source passage: Ch_03/Ch_03.md, lines 406-416; manuscript p. 63.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1994): *Continuous Univariate Distributions*, Volume 1, Second Edition, Wiley. · [ISBN 0-471-58495-9](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584959,descCd-description.html) (3) Jørgensen, B. (1982). Statistical Properties of the Generalized Inverse Gaussian Distribution. Lecture Notes in Statistics 9. Springer-Verlag, New York. · [DOI 10.1007/978-1-4612-5698-4](https://doi.org/10.1007/978-1-4612-5698-4)

---

### Result (3.17 gamma special cases and rescaling)

**Depends on:** Definition (3.17 gamma distribution), Definition (3.16 chi-square distribution), Definition (3.9 exponential distribution)

**Regime.** Gamma shape ${\alpha\gt0}$ and parameter ${\beta\gt0}$.

**Delivers.** Chi-square and exponential special cases and the scaled chi-square representation.

**Statement.**
The gamma distribution includes the chi-square as a special case when $\beta=1 / 2$ and $\alpha=r / 2$. That is, $\chi _ {r}^{2} \sim \mathop{\mathrm{gamma}}\nolimits(r / 2,1 / 2)$ and $\mathop{\mathrm{gamma}}\nolimits(\alpha, \beta) \sim \chi _ {2 \alpha}^{2} / 2 \beta$. The gamma distribution when $\alpha=1$ is exponential with $\lambda=1 / \beta$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of gamma special cases and rescaling): (1) Setting $\alpha = r/2 \gt 0$ and $\beta = 1/2$ in `Definition (3.17 gamma distribution)` yields $f(x \mid r/2, 1/2) = \frac{(1/2)^{r/2}}{\Gamma(r/2)}x^{r/2-1}\exp(-x/2) = \frac{1}{2^{r/2}\Gamma(r/2)}x^{r/2-1}\exp(-x/2)$, which is the $\chi _ {r}^{2}$ density (3.2) of `Definition (3.16 chi-square distribution)`. (2) Reading $\chi _ {2\alpha}^{2}/2\beta$ with operator precedence $Q/(2\beta)$ for $Q \sim \chi _ {2\alpha}^{2}$ (${\alpha \gt 0, \beta \gt 0}$), the linear bijection $x = q/(2\beta)$ on $(0, \infty)$ has inverse $q = 2\beta x$ and Jacobian $dq/dx = 2\beta \gt 0$ (Theorem 2.4), so $f _ {Q/(2\beta)}(x) = 2\beta f _ {\chi _ {2\alpha}^{2}}(2\beta x) = 2\beta\frac{1}{2^{\alpha}\Gamma(\alpha)}(2\beta x)^{\alpha-1}\exp(-\beta x) = \frac{\beta^{\alpha}}{\Gamma(\alpha)}x^{\alpha-1}\exp(-x\beta) = f(x \mid \alpha, \beta)$ (more generally, $cX \sim \mathop{\mathrm{gamma}}\nolimits(\alpha, \beta/c)$ for $X \sim \mathop{\mathrm{gamma}}\nolimits(\alpha, \beta)$ and $c \gt 0$, cf. Jørgensen (1982, Result (Eqs. 2.4-2.5))). (3) At $\alpha = 1$, $\Gamma(1) = 1$ (part 4 of Theorem A.28) gives $f(x \mid 1, \beta) = \beta\exp(-x\beta) = \frac{1}{1/\beta}\exp(-\frac{x}{1/\beta})$, the $\mathop{\mathrm{exponential}}\nolimits(\lambda)$ density of `Definition (3.9 exponential distribution)` with scale $\lambda = 1/\beta$.

**Note.** Section 3.17 Gamma Distribution. Source passage: Ch_03/Ch_03.md, lines 417-417; manuscript p. 63.

**Note (references).** (1) Jørgensen, B. (1982). Statistical Properties of the Generalized Inverse Gaussian Distribution. Lecture Notes in Statistics 9. Springer-Verlag, New York. · [DOI 10.1007/978-1-4612-5698-4](https://doi.org/10.1007/978-1-4612-5698-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L127-L137)

---

[Previous part](part_01.md) · [Next part](part_03.md)
