[Econometrics: records](../README.md) / [`ch05`](../ch05.md) / part 1 of 3

### Definition (5.2 standard normal distribution)

**Depends on:** none

**Statement.**
We say that a random variable $Z$ has the **standard normal distribution**, or **Gaussian**, written $Z \sim \mathrm{N}(0,1)$, if it has the density

$$
    \phi(x)=\frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{x^{2}}{2}\right), \quad-\infty\lt x\lt\infty .
$$

The standard normal density is typically written with the symbol $\phi(x)$ and the corresponding distribution function by $\Phi(x)$.

**Note (addendum).** Mathematical completion: Well-posedness of $\phi$ as a probability density with respect to Lebesgue measure on $(ℝ, ℬ(ℝ))$ requires Borel measurability, nonnegativity, and unit total mass: here $\phi \in C^{\infty}(ℝ)$ satisfies $0 \lt \phi(x) \le (2\pi)^{-1/2}$ for all $x \in ℝ$ and $\int _ {-\infty}^{\infty} \phi(x)\thinspace dx = 1$ (`hansen_2022_probabilitystatistics :: Theorem 5.1`). Consequently, $\Phi(x) = \int _ {-\infty}^{x} \phi(u)\thinspace du$ is a strictly increasing $C^{\infty}$ diffeomorphism $ℝ \to (0, 1)$ with $\Phi'(x) = \phi(x) \gt 0$, $\lim _ {x \to -\infty} \Phi(x) = 0$, $\lim _ {x \to +\infty} \Phi(x) = 1$, and uniquely defined smooth quantile inverse $\Phi^{-1} : (0, 1) \to ℝ$.

**Note.** Section 5.2 The Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 15-21; manuscript p. 138.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 5.1

**Depends on:** Definition (5.2 standard normal distribution), hansen_2022_probabilitystatistics :: Theorem 5.4, hansen_2022_probabilitystatistics :: Theorem 5.6

**Regime.** One standard normal random variable, positive integer order for the even-moment formula and positive real order for absolute moments.

**Delivers.** Moment finiteness, vanishing odd moments, even and absolute moment formulas.

**Statement.**
**Theorem 5.1** If $Z \sim \mathrm{\nobreakspace N}(0,1)$ then

1. All integer moments of $Z$ are finite.
2. All odd moments of $Z$ equal 0.
3. For any positive integer $m$

$$
    𝔼\left[Z^{2 m}\right]=(2 m-1)!!=(2 m-1) \times(2 m-3) \times \cdots \times 1 .
$$

4. For any $r\gt0$

$$
    𝔼\vert Z\vert^{r}=\frac{2^{r / 2}}{\sqrt{\pi}} \Gamma\left(\frac{r+1}{2}\right)
$$

where $\Gamma(t)=\int _ {0}^{\infty} u^{t-1} e^{-u} d u$ is the gamma function.

**Proof.** Not proved in source. The chapter introduction says: “For detail and mathematical proofs see Chapter 5 of Probability and Statistics for Economists.”

**Note (addendum).** Mathematical completion (omitted proof of Theorem 5.1): We prove item 4 first and deduce items 1–3 (`hansen_2022_probabilitystatistics :: Theorem 5.4`, `hansen_2022_probabilitystatistics :: Theorem 5.5`, `hansen_2022_probabilitystatistics :: Theorem 5.6`). (4) For any real $r \gt -1$ (in particular every $r \gt 0$, and $r = 0$ via $\Gamma(1/2) = \sqrt{\pi}$; whereas for $r \le -1$, $𝔼\vert Z\vert^{r} \ge 2\phi(1)\int _ {0}^{1} x^{r}\thinspace dx = +\infty$), evenness $\phi(-x) = \phi(x)$ gives $𝔼\vert Z\vert^{r} = \frac{2}{\sqrt{2\pi}}\int _ {0}^{\infty} x^{r} e^{-x^{2}/2}\thinspace dx$. Applying the $C^{\infty}$ bijection $u = x^{2}/2$ on $(0, \infty)$ ($x = (2u)^{1/2}$, $dx = 2^{-1/2}u^{-1/2}\thinspace du$) yields $𝔼\vert Z\vert^{r} = \frac{\sqrt{2}}{\sqrt{\pi}}\int _ {0}^{\infty} 2^{(r-1)/2} u^{(r+1)/2 - 1} e^{-u}\thinspace du = \frac{2^{r/2}}{\sqrt{\pi}}\Gamma\bigl(\frac{r+1}{2}\bigr) \lt \infty$ since $(r+1)/2 \gt 0$. (1) Setting $r = k \in ℤ _ {\ge 1}$ in item 4 (and $𝔼[Z^{0}] = 1$ at $k = 0$) proves $𝔼\vert Z\vert^{k} \lt \infty$ for all nonnegative integers $k$. (2) For any odd order ${2}m - 1$ ($m \in ℤ _ {\ge 1}$), absolute integrability $𝔼\vert Z\vert^{2m-1} \lt \infty$ from item 1 is essential before invoking symmetry (counterexample: a standard Cauchy variable has an even density yet undefined odd moments); substituting $v = -x$ then gives $\int _ {-\infty}^{0} x^{2m-1}\phi(x)\thinspace dx = -\int _ {0}^{\infty} v^{2m-1}\phi(v)\thinspace dv$, so $𝔼[Z^{2m-1}] = 0$. (3) Setting $r = 2m$ ($m \in ℤ _ {\ge 1}$) in item 4 and iterating $\Gamma(t + 1) = t\Gamma(t)$ $m$ times from $\Gamma(1/2) = \sqrt{\pi}$ (`hansen_2022_probabilitystatistics :: Theorem A.28`) gives $\Gamma\bigl(m + \frac{1}{2}\bigr) = \bigl(m - \frac{1}{2}\bigr)\bigl(m - \frac{3}{2}\bigr)\cdots\frac{1}{2}\sqrt{\pi} = 2^{-m}(2m - 1)!!\sqrt{\pi}$, whence $𝔼[Z^{2m}] = \frac{2^{m}}{\sqrt{\pi}}\cdot 2^{-m}(2m - 1)!!\sqrt{\pi} = (2m - 1)!!$ (equivalently by repeated integration by parts using $\phi'(x) = -x\phi(x){}$).

**Note.** Section 5.2 The Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 30-42; manuscript p. 139.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L36-L98)

---

### Definition (5.2 univariate normal distribution)

**Depends on:** Definition (5.2 standard normal distribution)

**Statement.**
If $Z \sim \mathrm{\nobreakspace N}(0,1)$ and $X=\mu+\sigma Z$ for $\mu \in ℝ$ and ${\sigma \geq 0}$ then $X$ has the **univariate normal distribution**, written $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$. By change-of-variables $X$ has the density

$$
    f(x)=\frac{1}{\sqrt{2 \pi \sigma^{2}}} \exp \left(-\frac{(x-\mu)^{2}}{2 \sigma^{2}}\right), \quad-\infty\lt x\lt\infty .
$$

The expectation and variance of $X$ are $\mu$ and $\sigma^{2}$, respectively.

**Note (addendum).** Mathematical completion: Although the affine definition $X = \mu + \sigma Z$ permits ${\sigma \ge 0}$ (and $\mu + \sigma Z \sim \mathrm{N}(\mu, \sigma^{2})$ holds for ${\sigma \lt 0}$ as well since $-Z \sim \mathrm{N}(0, 1){}$), the displayed Lebesgue density $f(x)$ requires strict positivity ${\sigma \gt 0}$ (`hansen_2022_probabilitystatistics :: Theorem 5.2`): at $\sigma = 0$, $X = \mu$ almost surely has the Dirac point-mass law $\delta _ {\mu}$, which is singular with respect to Lebesgue measure and has no density on $ℝ$. For ${\sigma \gt 0}$, $g(z) = \mu + \sigma z$ is a smooth bijection $ℝ \to ℝ$ with inverse $g^{-1}(x) = (x - \mu)/\sigma$ and Jacobian $\vert(g^{-1})'(x)\vert = 1/\sigma$, giving $f(x) = \sigma^{-1}\phi((x - \mu)/\sigma)$, while $𝔼[X] = \mu$ and $\mathop{\mathrm{var}}\nolimits[X] = \sigma^{2}$ hold for all ${\sigma \ge 0}$.

**Note.** Section 5.2 The Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 44-50; manuscript p. 139.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (5.3 multivariate standard normal distribution)

**Depends on:** Definition (5.2 standard normal distribution)

**Statement.**
We say that the $k$-vector $Z$ has a **multivariate standard normal distribution**, written $Z \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {k}\right)$, if it has the joint density

$$
    f(x)=\frac{1}{(2 \pi)^{k / 2}} \exp \left(-\frac{x^{\prime} x}{2}\right), \quad x \in ℝ^{k} .
$$

The mean and covariance matrix of $Z$ are 0 and $𝑰 _ {k}$, respectively. The multivariate joint density factors into the product of univariate normal densities, so the elements of $Z$ are mutually independent standard normals.

**Note (addendum).** Mathematical completion: Requires integer dimension $k \ge 1$ and $x = (x _ {1}, \dots, x _ {k})' \in ℝ^{k}$. Because $(2\pi)^{-k/2}\exp(-x'x/2) = \prod _ {j=1}^{k}\phi(x _ {j})$ (`hansen_2022_probabilitystatistics :: Definition 5.4`), Tonelli's theorem gives $\int _ {ℝ^{k}} f(x)\thinspace dx = \bigl(\int _ {-\infty}^{\infty}\phi(u)\thinspace du\bigr)^{k} = 1$, and $Z = (Z _ {1}, \dots, Z _ {k})' \sim \mathrm{N}(0, 𝑰 _ {k})$ if and only if $Z _ {1}, \dots, Z _ {k}$ are mutually independent $\mathrm{N}(0, 1)$ random variables, yielding $𝔼[Z] = 0$ and $\mathop{\mathrm{var}}\nolimits[Z] = 𝑰 _ {k}$ (`hansen_2022_probabilitystatistics :: Theorem 5.10`).

**Note.** Section 5.3 Multivariate Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 84-90; manuscript p. 140.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (5.3 multivariate normal distribution)

**Depends on:** Definition (5.3 multivariate standard normal distribution)

**Statement.**
If $Z \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {k}\right)$ and $X=\mu+𝑩 Z$ then the $k$-vector $X$ has a **multivariate normal distribution**, written $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ where $\Sigma=𝑩 𝑩^{\prime} \geq 0$. If ${\Sigma\gt0}$ then by change-of-variables $X$ has the joint density function

$$
    f(x)=\frac{1}{(2 \pi)^{k / 2} \mathop{\mathrm{det}}\nolimits(\Sigma)^{1 / 2}} \exp \left(-\frac{(x-\mu)^{\prime} \Sigma^{-1}(x-\mu)}{2}\right), \quad x \in ℝ^{k} .
$$

The expectation and covariance matrix of $X$ are $\mu$ and $\Sigma$, respectively. By setting $k=1$ you can check that the multivariate normal simplifies to the univariate normal.

**Note (addendum).** Mathematical completion: Allowing general rectangular $𝑩 \in ℝ^{k \times m}$ with $Z \sim \mathrm{N}(0, 𝑰 _ {m})$ (`hansen_2022_probabilitystatistics :: Definition 5.5`), the pushforward law of $X = \mu + 𝑩Z$ on $ℝ^{k}$ depends on $𝑩$ solely through $\Sigma = 𝑩𝑩' \ge 0$ because its characteristic function $𝔼[\exp(it'X)] = \exp(it'\mu - \frac{1}{2}t'𝑩𝑩't) = \exp(it'\mu - \frac{1}{2}t'\Sigma t)$ (and MGF $\exp(t'\mu + \frac{1}{2}t'\Sigma t)$, `hansen_2022_probabilitystatistics :: Theorem 5.14`) is uniquely determined by $(\mu, \Sigma)$; conversely, every symmetric positive semidefinite ${\Sigma \ge 0}$ in $ℝ^{k \times k}$ admits a square spectral factor $𝑩 = \Sigma^{1/2}$ with $𝑩𝑩' = \Sigma$. When ${\Sigma \gt 0}$ ($\det(\Sigma) \gt 0$), choosing nonsingular $𝑪 \in ℝ^{k \times k}$ with $\Sigma = 𝑪𝑪'$ gives $X \stackrel{d}{=} \mu + 𝑪\widetilde{Z}$ ($\widetilde{Z} \sim \mathrm{N}(0, 𝑰 _ {k}){}$) with inverse Jacobian $\vert\det(𝑪^{-1})\vert = \det(\Sigma)^{-1/2}$, yielding the displayed density (`hansen_2022_probabilitystatistics :: Theorem 5.11`); when $\mathop{\mathrm{rank}}\nolimits(\Sigma) = r \lt k$ (singular normal, as for $\widehat{𝒆} \mid 𝑿$ in `Theorem 5.6`), $X$ is supported on the $r$-dimensional affine subspace $\mu + \mathop{\mathrm{col}}\nolimits(\Sigma)$ of $k$-dimensional Lebesgue measure zero and admits no density on $ℝ^{k}$.

**Note.** Section 5.3 Multivariate Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 92-98; manuscript p. 141.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 5.2

**Depends on:** Definition (5.3 multivariate normal distribution), hansen_2022_probabilitystatistics :: Theorem 5.15

**Regime.** Multivariate normal input and a fixed affine transformation, possibly singular covariance.

**Delivers.** Distribution of an affine image of a normal vector.

**Statement.**
**Theorem 5.2** If $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ and $Y=𝒂+𝑩 X$, then $Y \sim \mathrm{\nobreakspace N}\left(𝒂+𝑩 \mu, 𝑩 \Sigma 𝑩^{\prime}\right)$.

**Proof.** Not proved in source. The chapter introduction says: “For detail and mathematical proofs see Chapter 5 of Probability and Statistics for Economists.”

**Note (addendum).** Mathematical completion (omitted proof of Theorem 5.2): Assume $X \in ℝ^{k}$ with $\mu \in ℝ^{k}$ and symmetric ${\Sigma \ge 0}$ (possibly singular), deterministic $𝒂 \in ℝ^{q}$, and deterministic $𝑩 \in ℝ^{q \times k}$ ($k, q \ge 1$; determinism—or independence from $X$ conditional on a sigma-field—is essential, since taking $B = \mathop{\mathrm{sgn}}\nolimits(X)$ for $X \sim \mathrm{N}(0, 1)$ yields $\vert X\vert$, which is half-normal). By `Definition (5.3 multivariate normal distribution)` (`hansen_2022_probabilitystatistics :: Definition 5.5`), $X \stackrel{d}{=} \mu + 𝑪Z$ for $Z \sim \mathrm{N}(0, 𝑰 _ {m})$ and $𝑪𝑪' = \Sigma$; substituting gives $Y \stackrel{d}{=} (𝒂 + 𝑩\mu) + (𝑩𝑪)Z$, which is multivariate normal with mean $𝒂 + 𝑩\mu$ and covariance $(𝑩𝑪)(𝑩𝑪)' = 𝑩\Sigma 𝑩' \ge 0$ (equivalently via MGFs, $𝔼[\exp(t'Y)] = \exp(t'𝒂)𝔼[\exp((𝑩't)'X)] = \exp(t'(𝒂 + 𝑩\mu) + \frac{1}{2}t'𝑩\Sigma 𝑩't)$ for all $t \in ℝ^{q}$, `hansen_2022_probabilitystatistics :: Theorem 5.15`).

**Note.** Section 5.3 Multivariate Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 102-102; manuscript p. 141.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L100-L109)

---

### Theorem 5.3

**Depends on:** Definition (5.3 multivariate normal distribution), Definition (5.3 multivariate standard normal distribution), Definition (5.2 standard normal distribution), hansen_2022_probabilitystatistics :: Theorem 5.12, hansen_2022_probabilitystatistics :: Theorem 5.13, hansen_2022_probabilitystatistics :: Theorem 5.15, hansen_2022_probabilitystatistics :: Theorem 5.18, hansen_2022_probabilitystatistics :: Theorem 5.19, hansen_2022_probabilitystatistics :: Theorem 5.23, hansen_2022_probabilitystatistics :: Theorem 5.20, hansen_2022_probabilitystatistics :: Theorem 5.16

**Regime.** Joint normality or independent standard normal and chi-square variables as specified by item. Inverse covariance blocks are positive definite where required.

**Delivers.** Normal moments, independence, affine and quadratic-form laws, Student t ratio, and conditional normal distributions.

**Statement.**
**Theorem 5.3 Properties of the Multivariate Normal Distribution**

1. The expectation and covariance matrix of $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ are $𝔼[X]=\mu$ and $\mathop{\mathrm{var}}\nolimits[X]=\Sigma$.
2. If $(X, Y)$ are multivariate normal, $X$ and $Y$ are uncorrelated if and only if they are independent.
3. If $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ and $Y=𝒂+𝑩 X$, then $Y \sim \mathrm{\nobreakspace N}\left(𝒂+𝑩 \mu, 𝑩 \Sigma 𝑩^{\prime}\right)$.
4. If $X \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {k}\right)$ then $X^{\prime} X \sim \chi _ {k}^{2}$, chi-square with $k$ degrees of freedom.
5. If $X \sim \mathrm{\nobreakspace N}(0, \Sigma)$ with ${\Sigma\gt0}$ then $X^{\prime} \Sigma^{-1} X \sim \chi _ {k}^{2}$ where $k=\mathop{\mathrm{dim}}\nolimits(X)$.
6. If $X \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ with $\Sigma\gt0, r \times r$, then $X^{\prime} \Sigma^{-1} X \sim \chi _ {r}^{2}(\lambda)$ where $\lambda=\mu^{\prime} \Sigma^{-1} \mu$.
7. If $Z \sim \mathrm{\nobreakspace N}(0,1)$ and $Q \sim \chi _ {k}^{2}$ are independent then $Z / \sqrt{Q / k} \sim t _ {k}$, student t with $k$ degrees of freedom.
8. If ( $Y, X$ ) are multivariate normal

$$
    \binom{Y}{X} \sim \mathrm{\nobreakspace N}\left(\binom{\mu _ {Y}}{\mu _ {X}},\left(\begin{array}{cc}
    \Sigma _ {Y Y} & \Sigma _ {Y X} \cr
    \Sigma _ {X Y} & \Sigma _ {X X}
    \end{array}\right)\right)
$$

with $\Sigma _ {Y Y}\gt0$ and $\Sigma _ {X X}\gt0$, then the conditional distributions are

$$
    \begin{aligned}
    & Y \mid X \sim \mathrm{\nobreakspace N}\left(\mu _ {Y}+\Sigma _ {Y X} \Sigma _ {X X}^{-1}\left(X-\mu _ {X}\right), \Sigma _ {Y Y}-\Sigma _ {Y X} \Sigma _ {X X}^{-1} \Sigma _ {X Y}\right) \cr
    & X \mid Y \sim \mathrm{\nobreakspace N}\left(\mu _ {X}+\Sigma _ {X Y} \Sigma _ {Y Y}^{-1}\left(Y-\mu _ {Y}\right), \Sigma _ {X X}-\Sigma _ {X Y} \Sigma _ {Y Y}^{-1} \Sigma _ {Y X}\right) .
    \end{aligned}
$$

**Proof.** Not proved in source. The chapter introduction says: “For detail and mathematical proofs see Chapter 5 of Probability and Statistics for Economists.”

**Note (addendum).** Mathematical completion (omitted proofs of items 1–8): (1) Writing $X = \mu + 𝑪Z$ with $Z \sim \mathrm{N}(0, 𝑰 _ {m})$ and $𝑪𝑪' = \Sigma \ge 0$, $𝔼[Z] = 0$ and $\mathop{\mathrm{var}}\nolimits[Z] = 𝑰 _ {m}$ yield $𝔼[X] = \mu$ and $\mathop{\mathrm{var}}\nolimits[X] = 𝑪𝑰 _ {m}𝑪' = \Sigma$ (`hansen_2022_probabilitystatistics :: Theorem 5.12`). (2) *Joint* normality of $(X', Y')' \in ℝ^{d _ {X}+d _ {Y}}$ is indispensable (counterexample for marginal normality: if $X \sim \mathrm{N}(0, 1)$ and $W \in \lbrace\pm 1\rbrace$ is an independent Rademacher sign, $Y = WX \sim \mathrm{N}(0, 1)$ satisfies $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$ yet $\vert Y\vert = \vert X\vert$). If $X \perp Y$, Fubini's theorem gives $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$; conversely, if $(X', Y')' \sim \mathrm{N}(\mu, \Sigma)$ has $\Sigma _ {XY} = 0$ (even when $\Sigma _ {XX} \ge 0$ or $\Sigma _ {YY} \ge 0$ is singular), the joint characteristic function factors as $𝔼[e^{it'X + is'Y}] = \exp(it'\mu _ {X} - \frac{1}{2}t'\Sigma _ {XX}t)\exp(is'\mu _ {Y} - \frac{1}{2}s'\Sigma _ {YY}s) = \varphi _ {X}(t)\varphi _ {Y}(s)$ for all $(t, s)$, proving $X \perp Y$ (`hansen_2022_probabilitystatistics :: Theorem 5.13`). (3) Proved in `Theorem 5.2` (`hansen_2022_probabilitystatistics :: Theorem 5.15`). (4) For $X \sim \mathrm{N}(0, 𝑰 _ {k})$ ($k \ge 1$) and $t \lt 1/2$, substituting $u = (1 - 2t)^{1/2}x$ ($dx = (1 - 2t)^{-k/2}\thinspace du$) gives $𝔼[e^{t X'X}] = (1 - 2t)^{-k/2}$, the $\chi _ {k}^{2}$ MGF (`hansen_2022_probabilitystatistics :: Theorem 5.18`). (5)–(6) For symmetric ${\Sigma \gt 0}$ ($r \times r$, $r \ge 1$) with nonsingular square root $𝑪 = \Sigma^{1/2}$, item 3 gives $U := 𝑪^{-1}X \sim \mathrm{N}(\mu^{\ast}, 𝑰 _ {r})$ ($\mu^{\ast} = 𝑪^{-1}\mu$, $\Vert\mu^{\ast}\Vert^{2} = \mu'\Sigma^{-1}\mu = \lambda$) and $X'\Sigma^{-1}X = U'U$; if $\mu = 0$, item 4 gives $U'U \sim \chi _ {r}^{2}$ (`hansen_2022_probabilitystatistics :: Theorem 5.19`), while for ${\mu \ne 0}$, an orthogonal matrix $𝑯$ with first column $\mu^{\ast}/\Vert\mu^{\ast}\Vert$ maps $U$ to $V = 𝑯'U \sim \mathrm{N}((\sqrt{\lambda}, 0, \dots, 0)', 𝑰 _ {r})$ so $U'U = V _ {1}^{2} + \sum _ {j=2}^{r}V _ {j}^{2}$ has MGF $(1 - 2t)^{-r/2}\exp\bigl(\frac{\lambda t}{1 - 2t}\bigr)$ ($t \lt 1/2$), matching $\chi _ {r}^{2}(\lambda)$ (`hansen_2022_probabilitystatistics :: Theorem 5.22`, `hansen_2022_probabilitystatistics :: Theorem 5.23`). (7) For independent $Z \sim \mathrm{N}(0, 1)$ and $Q \sim \chi _ {k}^{2}$ ($k \gt 0$, $ℙ(Q \gt 0) = 1$), conditioning on $Q$ gives $ℙ(Z/\sqrt{Q/k} \le x) = 𝔼[\Phi(x\sqrt{Q/k})]$; differentiating via dominated convergence ($\vert\phi(x\sqrt{Q/k})\sqrt{Q/k}\vert \le (2\pi k)^{-1/2}Q^{1/2} \in L^{1}$) and integrating against the $\chi _ {k}^{2}$ density yields $\frac{\Gamma((k+1)/2)}{\sqrt{k\pi}\Gamma(k/2)}(1 + x^{2}/k)^{-(k+1)/2}$, the $t _ {k}$ density (`hansen_2022_probabilitystatistics :: Theorem 5.20`). (8) Note that $Y \mid X$ requires only $\Sigma _ {XX} \gt 0$ (and $X \mid Y$ requires only $\Sigma _ {YY} \gt 0$): by item 3, $U := Y - \mu _ {Y} - \Sigma _ {YX}\Sigma _ {XX}^{-1}(X - \mu _ {X})$ and $X$ are jointly normal with $\mathop{\mathrm{cov}}\nolimits(U, X) = 0$ and $\mathop{\mathrm{var}}\nolimits[U] = \Sigma _ {YY} - \Sigma _ {YX}\Sigma _ {XX}^{-1}\Sigma _ {XY} \ge 0$, so $U \perp X$ by item 2, yielding the stated regular conditional normal law for $Y \mid X$ and symmetrically for $X \mid Y$ (`hansen_2022_probabilitystatistics :: Theorem 5.16`).

**Note.** Section 5.3 Multivariate Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 108-130; manuscript p. 141.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L341-L431). Also: [`theorem_5_3_item_8_of_posDef`](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L433-L456)

---

### Result (5.4 joint normality implies a normal linear CEF)

**Depends on:** Theorem 5.2, Theorem 5.3

**Regime.** Jointly normal outcome and regressors, best linear predictor with intercept.

**Delivers.** Linear conditional mean with an independent normal error of constant variance.

**Statement.**
We have shown that when $(Y, X)$ are jointly normally distributed they satisfy a normal linear CEF

$$
    Y=X^{\prime} \beta+\alpha+e
$$

where

$$
    e \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)
$$

is independent of $X$.
This result can also be deduced from Theorem 5.3.7.

**Proof.**
Suppose the variables ( $Y, X$ ) are jointly normally distributed. Consider the best linear predictor of $Y$ given $X$

$$
    Y=X^{\prime} \beta+\alpha+e .
$$

By the properties of the best linear predictor, $𝔼[X e]=0$ and $𝔼[e]=0$, so $X$ and $e$ are uncorrelated. Since $(e, X)$ is an affine transformation of the normal vector $(Y, X)$ it follows that $(e, X)$ is jointly normal (Theorem 5.2). Since $(e, X)$ is jointly normal and uncorrelated they are independent (Theorem 5.3). Independence implies that

$$
    𝔼[e \mid X]=𝔼[e]=0
$$

and

$$
    𝔼\left[e^{2} \mid X\right]=𝔼\left[e^{2}\right]=\sigma^{2}
$$

which are properties of a homoskedastic linear CEF.

**Note (printed slip).** The closing sentence prints “This result can also be deduced from Theorem 5.3.7.” Read Theorem 5.3.8: item 8 of Theorem 5.3 gives the conditional distribution of $Y$ given $X$, while item 7 is the student t ratio.

**Note (addendum).** Mathematical completion: Assume $(Y, X')' \in ℝ \times ℝ^{d}$ is jointly multivariate normal. Uniqueness of the best linear predictor slope $\beta = \Sigma _ {XX}^{-1}\Sigma _ {XY}$ (and direct application of item 8 of `Theorem 5.3`) holds when $\Sigma _ {XX} = \mathop{\mathrm{var}}\nolimits[X] \gt 0$, with $\alpha = \mu _ {Y} - \mu _ {X}'\beta$ and $\sigma^{2} = \Sigma _ {YY} - \Sigma _ {YX}\Sigma _ {XX}^{-1}\Sigma _ {XY} \ge 0$ (even if $\Sigma _ {XX} \ge 0$ is singular, setting $\beta = \Sigma _ {XX}^{-}\Sigma _ {XY}$ via the Moore–Penrose generalized inverse still satisfies $\Sigma _ {XX}\beta = \Sigma _ {XY}$ since $\Sigma _ {XY} \in \mathop{\mathrm{col}}\nolimits(\Sigma _ {XX})$, preserving $\mathop{\mathrm{cov}}\nolimits(X, e) = 0$). Explicitly, $(e, X')' = (-\alpha, 𝟎')' + \bigl[\substack{1\cr 𝟎}\mkern4mu \substack{-\beta'\cr 𝑰 _ {d}}\bigr] (Y, X')'$ is an affine transformation of $(Y, X')'$, so `Theorem 5.2` yields joint normality of $(e, X)$ with $e \sim \mathrm{N}(0, \sigma^{2})$, and item 2 of `Theorem 5.3` gives $e \perp X$. Joint normality of $(Y, X)$ cannot be relaxed to marginal normality of $X$: if $X \sim \mathrm{N}(0, 1)$ and $Y = X^{2}$, the BLP has $\beta = 0$, $\alpha = 1$, and $e = X^{2} - 1$, which is uncorrelated with $X$ yet non-normal and satisfies $𝔼[e \mid X] = X^{2} - 1 \ne 0$.

**Note.** The preceding projection argument derives independence and the two conditional moments. Section 5.4 Joint Normality and Linear Regression. Source passage: Ch_05/Ch_05.md, lines 154-167; proof lines 134-152; manuscript p. 142.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L458-L531)

---

### Definition (5.5 normal regression model)

**Depends on:** Definition (5.2 univariate normal distribution)

**Statement.**
The normal regression model is the linear regression model with an independent normal error

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    e & \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) .
    \end{aligned}
    \qquad (5.1)
$$

As we learned in Section 5.4, the normal regression model holds when $(Y, X)$ are jointly normally distributed. Normal regression, however, does not require joint normality. All that is required is that the conditional distribution of $Y$ given $X$ is normal (the marginal distribution of $X$ is unrestricted). In this sense the normal regression model is broader than joint normality. Notice that for notational convenience we have written (5.1) so that $X$ contains the intercept.

**Note (addendum).** Mathematical completion: In measure-theoretic (`StatLean`) terms, for fixed parameters $\beta \in ℝ^{k}$ and $\sigma^{2} \gt 0$, specifying $Y = X'\beta + e$ with conditional distribution $Y \mid X \sim \mathrm{N}(X'\beta, \sigma^{2})$ (equivalently $e \mid X \sim \mathrm{N}(0, \sigma^{2}){}$) is mathematically equivalent to requiring that $e := Y - X'\beta$ is statistically independent of $X$ ($e \perp X$) with marginal law $e \sim \mathrm{N}(0, \sigma^{2})$: indeed, for every $t \in ℝ$ and Borel set $B \in ℬ(ℝ^{k})$, $𝔼[e^{ite}\mathbb{1} _ {B}(X)] = 𝔼[\mathbb{1} _ {B}(X)𝔼[e^{ite} \mid X]] = e^{-\sigma^{2}t^{2}/2}ℙ(X \in B)$, so the joint law of $(e, X)$ is the product measure $\mathrm{N}(0, \sigma^{2}) \otimes P _ {X}$ while leaving the marginal distribution $P _ {X}$ completely arbitrary. Point identification of $(\beta, \sigma^{2})$ from the conditional law $P _ {Y \mid X}$ requires that $X$ is not supported on a proper linear hyperplane of $ℝ^{k}$ (e.g., $𝔼[XX'] \gt 0$ when $𝔼\Vert X\Vert^{2} \lt \infty$).

**Note.** Section 5.5 Normal Regression Model. Source passage: Ch_05/Ch_05.md, lines 173-183; manuscript p. 142.

---

### Definition (5.5 likelihood)

**Depends on:** none

**Statement.**
The **likelihood** is the name for the joint probability density of the data, evaluated at the observed sample, and viewed as a function of the parameters. The maximum likelihood estimator is the value which maximizes this likelihood function.

**Note (addendum).** Mathematical completion: Relative to a $\sigma$-finite dominating measure $\mu$ on the sample space (`hansen_2022_probabilitystatistics :: Definition 10.3`), the likelihood function is the Radon–Nikodym density $L _ {n}(\theta) = \frac{dP _ {\theta}}{d\mu}(\text{data})$. In regression models where the marginal distribution of the regressors $𝑿$ is governed by a parameter (or nonparametric law) $\psi$ that is variation-free of $(\beta, \sigma^{2})$, the joint density factors as $f(𝒚, 𝒙 \mid \beta, \sigma^{2}, \psi) = f(𝒚 \mid 𝒙; \beta, \sigma^{2})f _ {𝑿}(𝒙; \psi)$ with $f _ {𝑿}(𝑿; \psi) \gt 0$ almost surely, so maximizing the full joint likelihood over $(\beta, \sigma^{2})$ is algebraically identical to maximizing the conditional likelihood $f(𝒀 \mid 𝑿; \beta, \sigma^{2})$.

**Note.** Section 5.5 Normal Regression Model. Source passage: Ch_05/Ch_05.md, lines 186-186; manuscript p. 142.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (5.5 normal regression likelihood and log-likelihood)

**Depends on:** Definition (5.5 normal regression model), Definition (5.5 likelihood)

**Statement.**
First, observe that model (5.1) is equivalent to the statement that the conditional density of $Y$ given $X$ takes the form

$$
    f(y \mid x)=\frac{1}{\left(2 \pi \sigma^{2}\right)^{1 / 2}} \exp \left(-\frac{1}{2 \sigma^{2}}\left(y-x^{\prime} \beta\right)^{2}\right) .
$$

Under the assumption that the observations are mutually independent this implies that the conditional density of $\left(Y _ {1}, \ldots, Y _ {n}\right)$ given $\left(X _ {1}, \ldots, X _ {n}\right)$ is

$$
    \begin{aligned}
    f\left(y _ {1}, \ldots, y _ {n} \mid x _ {1}, \ldots, x _ {n}\right) & =\prod _ {i=1}^{n} f\left(y _ {i} \mid x _ {i}\right) \cr
    & =\prod _ {i=1}^{n} \frac{1}{\left(2 \pi \sigma^{2}\right)^{1 / 2}} \exp \left(-\frac{1}{2 \sigma^{2}}\left(y _ {i}-x _ {i}^{\prime} \beta\right)^{2}\right) \cr
    & =\frac{1}{\left(2 \pi \sigma^{2}\right)^{n / 2}} \exp \left(-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(y _ {i}-x _ {i}^{\prime} \beta\right)^{2}\right) \cr
    & \stackrel{\text { def }}{=} L _ {n}\left(\beta, \sigma^{2}\right) .
    \end{aligned}
$$

This is called the **likelihood function** when evaluated at the sample data.

For convenience it is typical to work with the natural logarithm

$$
    \log L _ {n}\left(\beta, \sigma^{2}\right)=-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} \stackrel{\text { def }}{=} \ell _ {n}\left(\beta, \sigma^{2}\right) \qquad (5.2)
$$

which is called the **log-likelihood function**.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    e & \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) .
    \end{aligned}
    \qquad (5.1)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (5.2) requires $n \ge 1$ and strict variance positivity $\sigma^{2} \in (0, \infty)$ so $2\pi\sigma^{2} \gt 0$, $L _ {n}(\beta, \sigma^{2}) \gt 0$, and $\ell _ {n} \in C^{\infty}(ℝ^{k} \times (0, \infty))$. Moreover, factoring the conditional density given the entire design matrix $𝑿 = (X _ {1}, \dots, X _ {n})'$ as $f(y _ {1}, \dots, y _ {n} \mid x _ {1}, \dots, x _ {n}) = \prod _ {i=1}^{n} f(y _ {i} \mid x _ {i})$ relies on mutual independence of the observation pairs $(Y _ {1}, X _ {1}), \dots, (Y _ {n}, X _ {n})$ (equivalently $𝒆 \perp 𝑿$ with $e _ {1}, \dots, e _ {n}$ mutually independent; in dynamic time-series regressions where $X _ {i}$ contains lagged dependent variables $Y _ {i-1}$, $\prod _ {i=1}^{n} f(y _ {i} \mid x _ {i})$ is instead the sequential prediction-error density conditional on initial values rather than the density conditional on the full matrix $𝑿$).

**Note.** Section 5.5 Normal Regression Model. Source passage: Ch_05/Ch_05.md, lines 189-214; manuscript p. 142-143.

---

### Definition (5.5 maximum likelihood estimator)

**Depends on:** Definition (5.5 normal regression likelihood and log-likelihood)

**Statement.**
The **maximum likelihood estimator** (**MLE**) $\left(\widehat{\beta} _ {\text {mle }}, \widehat{\sigma} _ {\text {mle }}^{2}\right)$ is the value which maximizes the log-likelihood. We can write the maximization problem as

$$
    \left(\widehat{\beta} _ {\mathrm{mle}}, \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)=\underset{\beta \in ℝ^{k}, \sigma^{2}\gt0}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}\left(\beta, \sigma^{2}\right) . \qquad (5.3)
$$

**Note (addendum).** Mathematical completion: Because the parameter space $\Theta = ℝ^{k} \times (0, \infty)$ in (5.3) is open and non-compact, existence and uniqueness of the argmax fail on two degenerate sample configurations (`hansen_2022_probabilitystatistics :: Definition 10.4`): (i) if $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$, $\ell _ {n}(\beta, \sigma^{2})$ is invariant along $\beta + \ker(𝑿)$, so $\widehat{\beta} _ {\mathrm{mle}}$ is not unique; and (ii) on the perfect-fit event $\lbrace 𝒀 \in \mathop{\mathrm{col}}\nolimits(𝑿)\rbrace$ where $\min _ {\beta \in ℝ^{k}}\sum _ {i=1}^{n}(Y _ {i} - X _ {i}'\beta)^{2} = 0$ (which occurs identically when $n \le k$ and $𝒀 \in \mathop{\mathrm{col}}\nolimits(𝑿){}$), $\lim _ {\sigma^{2} \downarrow 0}\ell _ {n}(\widehat{\beta}, \sigma^{2}) = +\infty$ so $\mathop{\mathrm{argmax}}\nolimits _ {\beta \in ℝ^{k}, \sigma^{2} \gt 0}\ell _ {n}(\beta, \sigma^{2}) = \emptyset$. Both degeneracies have probability zero when $n \gt k$, $\sigma^{2} \gt 0$, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$.

**Note.** Section 5.5 Normal Regression Model. Source passage: Ch_05/Ch_05.md, lines 216-220; manuscript p. 143.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (5.5 normal regression maximum likelihood estimates)

**Depends on:** Definition (5.5 maximum likelihood estimator)

**Regime.** Independent observations in the normal regression model with an invertible regressor cross-product and positive variance. Inherited: Definition (5.5 normal regression model).

**Delivers.** MLEs equal the OLS coefficient and mean squared residual estimators.

**Statement.**
That is, the MLE for $\beta$ is algebraically identical to the OLS estimator.

Thus the MLE for $\sigma^{2}$ is identical to the OLS/moment estimator from (3.26).

**Referenced equations:**

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} . \qquad (3.26)
$$

$$
    \left(\widehat{\beta} _ {\mathrm{mle}}, \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)=\underset{\beta \in ℝ^{k}, \sigma^{2}\gt0}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}\left(\beta, \sigma^{2}\right) . \qquad (5.3)
$$

**Proof.**
The maximizers ( $\widehat{\beta} _ {\text {mle }}, \widehat{\sigma} _ {\text {mle }}^{2}$ ) of (5.3) jointly solve the first-order conditions (FOC)

$$
    \begin{aligned}
    & 0=\left.\frac{\partial}{\partial \beta} \ell _ {n}\left(\beta, \sigma^{2}\right)\right\vert _ {\beta=\widehat{\beta} _ {\mathrm{mle}}, \sigma^{2}=\widehat{\sigma} _ {\mathrm{mle}}^{2}}=\frac{1}{\widehat{\sigma} _ {\mathrm{mle}}^{2}} \sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{mle}}\right)  \qquad (5.4)
    \end{aligned}
$$

$$
    \begin{aligned}
    & 0=\left.\frac{\partial}{\partial \sigma^{2}} \ell _ {n}\left(\beta, \sigma^{2}\right)\right\vert _ {\beta=\widehat{\beta} _ {\mathrm{mle}}, \sigma^{2}=\widehat{\sigma} _ {\mathrm{mle}}^{2}}=-\frac{n}{2 \widehat{\sigma} _ {\mathrm{mle}}^{2}}+\frac{1}{2 \widehat{\sigma} _ {\mathrm{mle}}^{4}} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{mle}}\right)^{2} . \qquad (5.5)
    \end{aligned}
$$

The first FOC (5.4) is proportional to the first-order conditions for the least squares minimization problem of Section 3.6. It follows that the MLE satisfies

$$
    \widehat{\beta} _ {\mathrm{mle}}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right)=\widehat{\beta} _ {\mathrm{ols}} .
$$

Solving the second FOC (5.5) for $\widehat{\sigma} _ {\text {mle }}^{2}$ we find

$$
    \widehat{\sigma} _ {\mathrm{mle}}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{mle}}\right)^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{ols}}\right)^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}=\widehat{\sigma} _ {\mathrm{ols}}^{2} .
$$

**Note (addendum).** Mathematical completion (global maximization of the concentrated log-likelihood): Solving the first-order conditions (5.4)–(5.5) alone does not certify a unique global maximum on the non-compact domain $ℝ^{k} \times (0, \infty)$—especially since $(\beta, \sigma^{2}) \mapsto \ell _ {n}(\beta, \sigma^{2})$ is *not* jointly concave on $ℝ^{k} \times (0, \infty)$ ($\partial^{2}\ell _ {n}/\partial(\sigma^{2})^{2} = \frac{n}{2\sigma^{4}} - \frac{\sum _ {i=1}^{n}(Y _ {i}-X _ {i}'\beta)^{2}}{\sigma^{6}} \gt 0$ for $\sigma^{2} \gt \frac{2}{n}\sum _ {i=1}^{n}(Y _ {i}-X _ {i}'\beta)^{2}$). Assume $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (so $𝑿'𝑿 \gt 0$) and $\widehat{𝒆}'\widehat{𝒆} \gt 0$ (which holds almost surely under `Definition (5.5 normal regression model)` when $n \gt k$, $\sigma^{2} \gt 0$, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$). First, for *every* fixed $\sigma^{2} \gt 0$, orthogonality $𝑿'\widehat{𝒆} = 𝟎$ yields $\sum _ {i=1}^{n}(Y _ {i} - X _ {i}'\beta)^{2} = \widehat{𝒆}'\widehat{𝒆} + (\beta - \widehat{\beta} _ {\mathrm{ols}})'(𝑿'𝑿)(\beta - \widehat{\beta} _ {\mathrm{ols}}) \ge \widehat{𝒆}'\widehat{𝒆}$, with strict inequality for all $\beta \ne \widehat{\beta} _ {\mathrm{ols}}$ because $𝑿'𝑿 \gt 0$; multiplying by $-(2\sigma^{2})^{-1} \lt 0$ gives $\ell _ {n}(\beta, \sigma^{2}) \le \ell _ {n}(\widehat{\beta} _ {\mathrm{ols}}, \sigma^{2})$ for all $(\beta, \sigma^{2}) \in ℝ^{k} \times (0, \infty)$, with equality iff $\beta = \widehat{\beta} _ {\mathrm{ols}}$. Second, setting $\widehat{\sigma} _ {\mathrm{ols}}^{2} = n^{-1}\widehat{𝒆}'\widehat{𝒆} \gt 0$ in the concentrated (profile) log-likelihood $\ell _ {n}^{c}(\sigma^{2}) := \ell _ {n}(\widehat{\beta} _ {\mathrm{ols}}, \sigma^{2}) = -\frac{n}{2}\log(2\pi\sigma^{2}) - \frac{n\widehat{\sigma} _ {\mathrm{ols}}^{2}}{2\sigma^{2}}$ and applying the strict concavity inequality $\log u \le u - 1$ (valid for all $u \gt 0$, with equality iff $u = 1$) at $u = \widehat{\sigma} _ {\mathrm{ols}}^{2}/\sigma^{2} \gt 0$ gives $\ell _ {n}^{c}(\sigma^{2}) - \ell _ {n}^{c}(\widehat{\sigma} _ {\mathrm{ols}}^{2}) = \frac{n}{2}\bigl[\log\bigl(\frac{\widehat{\sigma} _ {\mathrm{ols}}^{2}}{\sigma^{2}}\bigr) - \frac{\widehat{\sigma} _ {\mathrm{ols}}^{2}}{\sigma^{2}} + 1\bigr] \le 0$, with equality iff $\sigma^{2} = \widehat{\sigma} _ {\mathrm{ols}}^{2}$. Hence $(\widehat{\beta} _ {\mathrm{ols}}, \widehat{\sigma} _ {\mathrm{ols}}^{2})$ is the unique strict global maximizer of $\ell _ {n}$ over $ℝ^{k} \times (0, \infty)$.

**Note.** Section 5.5 solves the two score equations. The two statement sentences follow their respective estimates. The coefficient normal equations are developed in Section 3.6. Equation (3.26) defines the OLS variance estimator. Section 5.5 Normal Regression Model. Source passage: Ch_05/Ch_05.md, lines 244-244, 252-252; proof lines 224-242, 246-250; manuscript p. 143.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L583-L716)

---

### Result (5.5 maximized log-likelihood)

**Depends on:** Result (5.5 normal regression maximum likelihood estimates), Definition (5.5 normal regression likelihood and log-likelihood)

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model).

**Delivers.** Closed form for the maximized normal log-likelihood.

**Statement.**

$$
    \ell _ {n}\left(\widehat{\beta} _ {\mathrm{mle}}, \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)=-\frac{n}{2} \log \left(2 \pi \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)-\frac{n}{2} . \qquad (5.6)
$$

**Referenced equations:**

$$
    \log L _ {n}\left(\beta, \sigma^{2}\right)=-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} \stackrel{\text { def }}{=} \ell _ {n}\left(\beta, \sigma^{2}\right) \qquad (5.2)
$$

**Proof.**
Plugging the estimators into (5.2) we obtain the maximized log-likelihood

$$
    \ell _ {n}\left(\widehat{\beta} _ {\mathrm{mle}}, \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)=-\frac{n}{2} \log \left(2 \pi \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)-\frac{n}{2} . \qquad (5.6)
$$

**Note (addendum).** Mathematical completion: Finiteness of (5.6) requires only $\widehat{\sigma} _ {\mathrm{mle}}^{2} \gt 0$; $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ is needed only for uniqueness of $\widehat{\beta} _ {\mathrm{mle}}$ and its closed form (if $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$ and $𝒀 \notin \mathop{\mathrm{col}}\nolimits(𝑿)$, every least squares solution attains the same finite maximum). Under $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\widehat{\sigma} _ {\mathrm{mle}}^{2} = n^{-1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2} \gt 0$ (which holds with probability ${1}$ under `Definition (5.5 normal regression model)` when $n \gt k$, $\sigma^{2} \gt 0$, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$; if $n = k$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, then $\widehat{𝒆} = 𝟎$ gives $\widehat{\sigma} _ {\mathrm{mle}}^{2} = 0$ and $\sup _ {\beta, \sigma^{2} \gt 0}\ell _ {n}(\beta, \sigma^{2}) = +\infty$). When $\widehat{\sigma} _ {\mathrm{mle}}^{2} \gt 0$, substituting $\sum _ {i=1}^{n}(Y _ {i} - X _ {i}'\widehat{\beta} _ {\mathrm{mle}})^{2} = n\widehat{\sigma} _ {\mathrm{mle}}^{2}$ into (5.2) cancels $\widehat{\sigma} _ {\mathrm{mle}}^{2}$ in the second term to give $-\frac{n}{2}\log(2\pi\widehat{\sigma} _ {\mathrm{mle}}^{2}) - \frac{n}{2}$.

**Note.** The author gives the substitution and its value in (5.6). The displayed result closes the argument. Section 5.5 Normal Regression Model. Source passage: Ch_05/Ch_05.md, lines 258-260; proof lines 256-260; manuscript p. 144.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L718-L734)

---

### Theorem 5.4

**Depends on:** Definition (5.5 normal regression model), Theorem 5.2

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model).

**Delivers.** Exact conditional normal distribution of the OLS coefficient vector.

**Statement.**
**Theorem 5.4** In the normal regression model,

$$
    \widehat{\beta} \mid 𝑿 \sim \mathrm{N}\left(\beta, \sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}\right) .
$$

**Proof.**
The normality assumption $e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$ combined with independence of the observations has the multivariate implication

$$
    𝒆 \mid 𝑿 \sim \mathrm{N}\left(0, 𝑰 _ {n} \sigma^{2}\right) .
$$

That is, the error vector $𝒆$ is independent of $𝑿$ and is normally distributed.

Recall that the OLS estimator satisfies

$$
    \widehat{\beta}-\beta=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒆
$$

which is a linear function of $𝒆$. Since linear functions of normals are also normal (Theorem 5.2) this implies that conditional on $𝑿$,

$$
    \begin{aligned}
    \widehat{\beta}-\beta & \mid 𝑿 \sim\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} \mathrm{N}\left(0, 𝑰 _ {n} \sigma^{2}\right) \cr
    & \sim \mathrm{N}\left(0, \sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \cr
    & =\mathrm{N}\left(0, \sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}\right) .
    \end{aligned}
$$

This shows that under the assumption of normal errors the OLS estimator has an exact normal distribution.

**Note (addendum).** Mathematical completion: Exact `Mathlib` / `StatLean` hypotheses require mutually independent pairs $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ ($n \ge k \ge 1$) satisfying `Definition (5.5 normal regression model)` with $\sigma^{2} \ge 0$ ($\sigma^{2} \gt 0$ for a nondegenerate Lebesgue density on $ℝ^{k}$), evaluated conditionally on the event $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ (assuming $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, i.e. $𝑿'𝑿 \gt 0$ a.s.; if $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$, $(𝑿'𝑿)^{-1}$ does not exist). Mutual independence of $(e _ {1}, X _ {1}), \dots, (e _ {n}, X _ {n})$ together with $e _ {i} \perp X _ {i}$ and $e _ {i} \sim \mathrm{N}(0, \sigma^{2})$ implies $𝔼[\exp(it'𝒆)\prod _ {i=1}^{n}\mathbb{1} _ {B _ {i}}(X _ {i})] = \exp(-\frac{1}{2}\sigma^{2}t't)\prod _ {i=1}^{n}ℙ(X _ {i} \in B _ {i})$ for all $t \in ℝ^{n}$ and Borel $B _ {i} \in ℬ(ℝ^{k})$, so $𝒆 \sim \mathrm{N}(𝟎, \sigma^{2}𝑰 _ {n})$ is independent of $𝑿$; conditioning on $𝑿 = 𝒙$ with $𝒙'𝒙 \gt 0$ fixes $𝑨(𝒙) = (𝒙'𝒙)^{-1}𝒙'$ and yields $\widehat{\beta} \mid 𝑿 = 𝒙 \sim \mathrm{N}(\beta, \sigma^{2}(𝒙'𝒙)^{-1})$ by `Theorem 5.2` (`hansen_2022_probabilitystatistics :: Theorem 5.15`). Crucially, when $𝑿$ is random, the *unconditional* distribution of $\widehat{\beta} = \beta + \sigma(𝑿'𝑿)^{-1/2}𝑼$ ($𝑼 \sim \mathrm{N}(𝟎, 𝑰 _ {k})$ independent of $𝑿$) is a scale mixture of normals and is generally **non-normal** (for jointly normal $(Y, X)$ in `Theorem 5.5`, $𝔼\Vert\widehat{\beta}\Vert^{r} = +\infty$ for $r \ge n - k + 1$, whereas every normal law has finite moments of all orders by `Theorem 5.1`).

**Note.** The end of Section 5.6 on folio 144 and the opening sentence on folio 145 transform the normal error vector. The stacked design and OLS coefficient are the matrix notation of Chapter 3. Section 5.6 Distribution of OLS Coefficient Vector. Source passage: Ch_05/Ch_05.md, lines 300-304; proof lines 274-298; manuscript p. 145.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L863-L892). Also: [`theorem_5_4`](../../../lean/Hansen_METRICS/Ch05/NormalDistributionsAndMLE.lean#L736-L773)

---

[Next part](part_02.md)
