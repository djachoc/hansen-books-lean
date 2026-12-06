[Probability and Statistics: records](../README.md) / [`ch05`](../ch05.md) / part 1 of 3

### Definition 5.1

**Depends on:** none

**Statement.**
**Definition 5.1** A random variable $Z$ has the **standard normal distribution**, written $Z \sim \mathrm{\nobreakspace N}(0,1)$, if it has the density

$$
    \phi(x)=\frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{x^{2}}{2}\right), \quad x \in ℝ .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\phi$ as a probability density with respect to Lebesgue measure $\lambda _ {\mathrm{Leb}}$ on $(ℝ, ℬ(ℝ))$ requires Borel measurability, nonnegativity, and unit total mass (`hansen_2022_econometrics :: Definition (5.2 standard normal distribution)`). Here $\phi \in C^{\infty}(ℝ)$ satisfies $0 \lt \phi(x) \le \phi(0) = (2\pi)^{-1/2}$ for all $x \in ℝ$ with $\phi'(x) = -x\phi(x)$ and $(\log \phi)''(x) = -1 \lt 0$ (strict log-concavity), and the normalization $\int _ {-\infty}^{\infty}\phi(x)\thinspace dx = 1$ is proved in `Theorem 5.1`; in `Mathlib` / `StatLean` terms, $Z \sim \mathrm{N}(0, 1)$ means the pushforward law $ℙ _ {Z}$ on $(ℝ, ℬ(ℝ))$ has Radon–Nikodym derivative $\frac{dℙ _ {Z}}{d\lambda _ {\mathrm{Leb}}} = \phi$, characterized equivalently by its Fourier transform $𝔼[\exp(itZ)] = \exp(-t^{2}/2)$ (Bass (2024, Proposition 16.5)) or by Stein's identity $𝔼[Z f(Z)] = 𝔼[f'(Z)]$ (Chen, Goldstein, and Shao (2011, Lemma 2.1)).

**Note.** Section 5.2 Univariate Normal. Source passage: Ch_05/Ch_05.md, lines 11-15; manuscript p. 113.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (5.2 standard normal distribution function)

**Depends on:** Definition 5.1

**Statement.**
The standard normal density is typically written with the symbol $\phi(x)$. The distribution function is not available in closed form but is written as

$$
    \Phi(x)=\int _ {-\infty}^{x} \phi(u) d u .
$$

**Note (addendum).** Mathematical completion: Because $\phi \in C^{\infty}(ℝ)$ satisfies $\phi(u) \gt 0$ everywhere and $\int _ {-\infty}^{\infty}\phi(u)\thinspace du = 1$ (`Theorem 5.1`), the improper Lebesgue integral $\Phi(x) = \int _ {-\infty}^{x}\phi(u)\thinspace du$ converges for every $x \in ℝ$, takes values strictly in $(0, 1)$, and by `Theorem A.19` and `Theorem A.20` satisfies $\Phi \in C^{\infty}(ℝ)$ with $\Phi'(x) = \phi(x) \gt 0$. Consequently, $\Phi : ℝ \to (0, 1)$ is a strictly increasing $C^{\infty}$ diffeomorphism with $\lim _ {x \to -\infty}\Phi(x) = 0$ and $\lim _ {x \to +\infty}\Phi(x) = 1$, ensuring both that division by $\Phi(x)$ and $1 - \Phi(x)$ is valid at every finite $x \in ℝ$ (`Definition 5.3`, `Theorem 5.8`) and that the quantile inverse $\Phi^{-1} : (0, 1) \to ℝ$ is uniquely defined and smooth with $(\Phi^{-1})'(p) = 1/\phi(\Phi^{-1}(p))$ (while $\Phi$ has no elementary antiderivative by Liouville's theorem, $\Phi(x) = \frac{1}{2}[1 + \mathop{\mathrm{erf}}\nolimits(x/\sqrt{2})]$). Furthermore, for all $x \gt 0$ the upper tail obeys the Gordon–Birnbaum Mills-ratio bounds $\frac{x}{1 + x^{2}}\phi(x) \le 1 - \Phi(x) \le \frac{1}{x}\phi(x)$ (Chen, Goldstein, and Shao (2011, Equation (2.82)), in the proof of their Lemma 2.3), and both $\Phi$ and $1 - \Phi$ are strictly log-concave on $ℝ$ since $(\log \Phi)''(x) = -\frac{\phi(x)}{\Phi(x)}\bigl(x + \frac{\phi(x)}{\Phi(x)}\bigr) \lt 0$ (`Theorem 5.7`; Bagnoli and Bergstrom (2005, Theorem 1); `hansen_2022_econometrics :: Result (25.5 global concavity of probit and logit log-likelihoods)`).

**Note.** Section 5.2 Univariate Normal. Source passage: Ch_05/Ch_05.md, lines 17-21; manuscript p. 113.

**Note (references).** (1) Bagnoli, Mark and Ted Bergstrom (2005): “Log-concave probability and its applications,” *Economic Theory*, 26, 445-469. · [DOI 10.1007/s00199-004-0514-4](https://doi.org/10.1007/s00199-004-0514-4) (2) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 5.1

**Depends on:** Definition 5.1, Exercise 5.1

**Regime.** Standard normal density on the real line. No moment condition.

**Delivers.** Unit integral of the standard normal density.

**Statement.**
**Theorem 5.1** $\int _ {-\infty}^{\infty} \phi(x) d x=1$.

**Proof.** Not proved in source. The book says: "For the proof see Exercise 5.1."

**Note (addendum).** Mathematical completion (omitted proof of $\int _ {-\infty}^{\infty}\phi(x)\thinspace dx = 1$): Applying the smooth strictly increasing linear substitution $u = x/\sqrt{2}$ ($dx = \sqrt{2}\thinspace du$) on $ℝ$ and invoking the Gaussian integral `Theorem A.27` ($\int _ {-\infty}^{\infty}\exp(-u^{2})\thinspace du = \sqrt{\pi}$) gives $\int _ {-\infty}^{\infty}\phi(x)\thinspace dx = \frac{1}{\sqrt{2\pi}}\int _ {-\infty}^{\infty}\exp(-x^{2}/2)\thinspace dx = \frac{\sqrt{2}}{\sqrt{2\pi}}\int _ {-\infty}^{\infty}\exp(-u^{2})\thinspace du = \frac{1}{\sqrt{\pi}}\sqrt{\pi} = 1$ (`hansen_2022_econometrics :: Definition (5.2 standard normal distribution)`). Directly without `Theorem A.27`, Tonelli's theorem on $ℝ^{2}$ (Bass (2024, Theorem 11.3); `Theorem A.23`) and the polar $C^{\infty}$-diffeomorphism $(r, \theta) \mapsto (r\cos\theta, r\sin\theta)$ from $(0, \infty) \times (0, 2\pi)$ onto $ℝ^{2} \setminus \lbrace[0, \infty) \times \lbrace0\rbrace\rbrace$ (whose complement has two-dimensional Lebesgue measure zero) with Jacobian determinant $r \gt 0$ give $\bigl(\int _ {-\infty}^{\infty}\phi(x)\thinspace dx\bigr)^{2} = \frac{1}{2\pi}\int _ {ℝ^{2}}\exp(-(x^{2} + y^{2})/2)\thinspace dx\thinspace dy = \frac{1}{2\pi}\int _ {0}^{2\pi}\int _ {0}^{\infty}r\exp(-r^{2}/2)\thinspace dr\thinspace d\theta = \lim _ {R \to \infty}[-\exp(-r^{2}/2)] _ {0}^{R} = 1$, and ${\phi \gt 0}$ selects the positive square root.

**Note.** The book defers the proof to Exercise 5.1, which is marked UNVERIFIED (an exercise posed without a solution). Section 5.2 Univariate Normal. Source passage: Ch_05/Ch_05.md, lines 27-27; manuscript p. 113.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L60-L64)

---

### Result (5.2 standard normal symmetry)

**Depends on:** Definition 5.1, Definition (5.2 standard normal distribution function)

**Regime.** Standard normal distribution. No moment condition.

**Delivers.** Reflection identities for the density and distribution function.

**Statement.**
Thus $\phi(x)=\phi(-x)$ and $\Phi(x)=1-\Phi(-x)$.

**Proof.**
The standard normal density $\phi(x)$ is symmetric about 0.

**Note (addendum).** Mathematical completion: First, $(-x)^{2} = x^{2}$ for all $x \in ℝ$, so $\phi(-x) = (2\pi)^{-1/2}\exp(-(-x)^{2}/2) = \phi(x)$ (and hence $-Z \sim \mathrm{N}(0, 1)$ whenever $Z \sim \mathrm{N}(0, 1){}$). Second, for the omitted CDF identity, substituting $v = -u$ ($d u = -d v$) into $\Phi(-x) = \int _ {-\infty}^{-x}\phi(u)\thinspace du$ and using $\phi(-v) = \phi(v)$ together with `Theorem 5.1` yields $\Phi(-x) = \int _ {x}^{\infty}\phi(-v)\thinspace dv = \int _ {x}^{\infty}\phi(v)\thinspace dv = \int _ {-\infty}^{\infty}\phi(v)\thinspace dv - \int _ {-\infty}^{x}\phi(v)\thinspace dv = 1 - \Phi(x)$, whence $\Phi(x) = 1 - \Phi(-x)$ for all $x \in ℝ$ (in particular $\Phi(0) = 1/2$, and applying $\Phi^{-1}$ to $\Phi(-\Phi^{-1}(p)) = 1 - p$ gives quantile antisymmetry $\Phi^{-1}(1 - p) = -\Phi^{-1}(p)$ for all $p \in (0, 1){}$).

**Note.** The preceding sentence identifies symmetry of the density about zero. Section 5.2 Univariate Normal. Source passage: Ch_05/Ch_05.md, lines 32-32; proof lines 31-31; manuscript p. 113.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L66-L91)

---

### Definition 5.2

**Depends on:** Definition 5.1

**Statement.**
**Definition 5.2** If $Z \sim \mathrm{\nobreakspace N}(0,1)$ and $X=\mu+\sigma Z$ for $\mu \in ℝ$ and ${\sigma \geq 0}$ then $X$ has the **normal distribution**, written $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$.

**Note (addendum).** Mathematical completion: Writing $X \sim \mathrm{N}(\mu, \sigma^{2})$ characterizes the Borel probability law $ℙ _ {X}$ on $(ℝ, ℬ(ℝ))$ as the pushforward of $\mathrm{N}(0, 1)$ under $z \mapsto \mu + \sigma z$ (`hansen_2022_econometrics :: Definition (5.2 univariate normal distribution)`), rather than requiring $X$ to be realized on the same probability space from a specific variable $Z$; moreover, for any ${\sigma \lt 0}$, $\mu + \sigma Z = \mu + \vert\sigma\vert(-Z) \sim \mathrm{N}(\mu, \sigma^{2})$ because $-Z \sim \mathrm{N}(0, 1)$ by `Result (5.2 standard normal symmetry)`. Crucially, allowing $\sigma = 0$ includes the degenerate normal law $\mathrm{N}(\mu, 0) = \delta _ {\mu}$ (Dirac point mass at $\mu$), which is singular with respect to Lebesgue measure on $ℝ$ and admits no Lebesgue density (hence ${\sigma \gt 0}$ is required in `Theorem 5.2`, whereas the MGF formula in `Theorem 5.3` and characteristic function $𝔼[\exp(itX)] = \exp(i\mu t - \frac{1}{2}\sigma^{2}t^{2})$ in Bass (2024, Proposition 16.5) unify both ${\sigma \gt 0}$ and $\sigma = 0$).

**Note.** Section 5.2 Univariate Normal. Source passage: Ch_05/Ch_05.md, lines 34-34; manuscript p. 113.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 5.2

**Depends on:** Definition 5.2, Definition 5.1

**Regime.** Univariate normal with positive scale. No additional moment condition is stated.

**Delivers.** Density of a location-scale normal variable.

**Statement.**
**Theorem 5.2** If $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ and ${\sigma\gt0}$ then $X$ has the density

$$
    f\left(x \mid \mu, \sigma^{2}\right)=\frac{1}{\sqrt{2 \pi \sigma^{2}}} \exp \left(-\frac{(x-\mu)^{2}}{2 \sigma^{2}}\right) \quad x \in ℝ .
$$

**Proof.**
This density is obtained by the change-of-variables formula.

**Note (addendum).** Mathematical completion: Strict positivity ${\sigma \gt 0}$ is necessary because at $\sigma = 0$, $X = \mu$ almost surely has Dirac law $\delta _ {\mu}$ and admits no Lebesgue density (`hansen_2022_econometrics :: Definition (5.2 univariate normal distribution)`). To supply the explicit change-of-variables derivation (`Theorem 2.4`): for ${\sigma \gt 0}$, $g(z) = \mu + \sigma z$ is a strictly increasing $C^{\infty}$ bijection of $ℝ$ onto $ℝ$ with inverse $g^{-1}(x) = (x - \mu)/\sigma$ and Jacobian $\vert(g^{-1})'(x)\vert = 1/\sigma$, so $f(x \mid \mu, \sigma^{2}) = \phi(g^{-1}(x))\vert(g^{-1})'(x)\vert = \frac{1}{\sigma}\phi\bigl(\frac{x - \mu}{\sigma}\bigr) = \frac{1}{\sqrt{2\pi\sigma^{2}}}\exp\bigl(-\frac{(x - \mu)^{2}}{2\sigma^{2}}\bigr)$ for all $x \in ℝ$, with CDF $F _ {X}(x) = \Phi((x - \mu)/\sigma)$, while `Theorem 5.5` gives $𝔼[X] = \mu + \sigma 𝔼[Z] = \mu$ and $\mathop{\mathrm{var}}\nolimits[X] = \sigma^{2}\mathop{\mathrm{var}}\nolimits[Z] = \sigma^{2}$ for all ${\sigma \ge 0}$.

**Note.** The sentence immediately after the density identifies the change-of-variables argument. Section 5.2 Univariate Normal. Source passage: Ch_05/Ch_05.md, lines 36-40; proof lines 42-42; manuscript p. 113.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L99-L116). Also: [`theorem_5_2_gaussianReal`](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L118-L128)

---

### Theorem 5.3

**Depends on:** Definition 5.2, Exercise 5.6

**Regime.** Univariate normal with mean μ and variance σ². No additional moment condition is stated.

**Delivers.** Moment generating function of the univariate normal.

**Statement.**
**Theorem 5.3** The moment generating function of $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ is $M(t)=\exp \left(\mu t+\sigma^{2} t^{2} / 2\right)$.

**Proof.** Not proved in source. The book says: "For the proof see Exercise 5.6."

**Note (addendum).** Mathematical completion (omitted proof of $M(t) = \exp(\mu t + \sigma^{2}t^{2}/2){}$): The formula holds for every $t \in ℝ$, $\mu \in ℝ$, and ${\sigma \ge 0}$. First, for $Z \sim \mathrm{N}(0, 1)$ and any $s \in ℝ$, completing the square in the exponent gives $s z - z^{2}/2 = s^{2}/2 - (z - s)^{2}/2$; hence $M _ {Z}(s) = 𝔼[e^{sZ}] = \int _ {-\infty}^{\infty}\frac{1}{\sqrt{2\pi}}\exp(sz - z^{2}/2)\thinspace dz = \exp(s^{2}/2)\int _ {-\infty}^{\infty}\frac{1}{\sqrt{2\pi}}\exp(-(z - s)^{2}/2)\thinspace dz = \exp(s^{2}/2)$, because the translation $u = z - s$ ($d u = d z$) reduces the remaining integral to $\int _ {-\infty}^{\infty}\phi(u)\thinspace du = 1$ by `Theorem 5.1`. Second, by `Definition 5.2`, $X \stackrel{d}{=} \mu + \sigma Z$ (${\sigma \ge 0}$), so for every $t \in ℝ$, $M(t) = 𝔼[\exp(t(\mu + \sigma Z))] = \exp(\mu t)M _ {Z}(\sigma t) = \exp(\mu t + \sigma^{2}t^{2}/2) \lt \infty$ (including $\sigma = 0$, where $M(t) = \exp(\mu t){}$). For the companion characteristic function $\varphi _ {X}(t) = 𝔼[\exp(itX)] = \exp(i\mu t - \sigma^{2}t^{2}/2)$ (Bass (2024, Proposition 16.5)), a purely real contour-free proof differentiates $\varphi _ {Z}(s) = \int _ {-\infty}^{\infty}e^{isz}\phi(z)\thinspace dz$ under the integral sign via `Theorem A.22` ($\vert iz e^{isz}\phi(z)\vert = \vert z\vert\phi(z) \in ℒ^{1}(ℝ){}$) and integrates by parts via $\phi'(z) = -z\phi(z)$ (`Theorem A.21`; Chen, Goldstein, and Shao (2011, Lemma 2.1)) to get $\varphi _ {Z}'(s) = i\int _ {-\infty}^{\infty}e^{isz}(-\phi'(z))\thinspace dz = -s\varphi _ {Z}(s)$ with $\varphi _ {Z}(0) = 1$, whence $\frac{d}{ds}\bigl(e^{s^{2}/2}\varphi _ {Z}(s)\bigr) = 0$, $\varphi _ {Z}(s) = e^{-s^{2}/2}$, and $\varphi _ {X}(t) = e^{i\mu t}\varphi _ {Z}(\sigma t) = \exp(i\mu t - \sigma^{2}t^{2}/2)$.

**Note.** The book defers the proof to Exercise 5.6, which is marked UNVERIFIED (an exercise posed without a solution). Section 5.2 Univariate Normal. Source passage: Ch_05/Ch_05.md, lines 44-44; manuscript p. 114.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L130-L135). Also: [`theorem_5_3_hasLaw`](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L137-L142)

---

### Theorem 5.4

**Depends on:** Definition 5.1, Definition A.20

**Regime.** Standard normal variable and any real r > 0. No additional moment condition is stated.

**Delivers.** Closed form for the rth absolute moment.

**Statement.**
**Theorem 5.4** If $Z \sim \mathrm{\nobreakspace N}(0,1)$ then for any $r\gt0$

$$
    𝔼\vert Z\vert^{r}=\frac{2^{r / 2}}{\sqrt{\pi}} \Gamma\left(\frac{r+1}{2}\right)
$$

where $\Gamma(t)$ is the gamma function (Definition A.20).

**Proof.**


$$
    \begin{aligned}
    𝔼\vert Z\vert^{r} & =\int _ {-\infty}^{\infty}\vert x\vert^{r} \frac{1}{\sqrt{2 \pi}} \exp \left(-x^{2} / 2\right) d x \cr
    & =\frac{\sqrt{2}}{\sqrt{\pi}} \int _ {0}^{\infty} x^{r} \exp \left(-x^{2} / 2\right) d x \cr
    & =\frac{2^{r / 2}}{\sqrt{\pi}} \int _ {0}^{\infty} u^{(r-1) / 2} \exp (-u) d t \cr
    & =\frac{2^{r / 2}}{\sqrt{\pi}} \Gamma\left(\frac{r+1}{2}\right) .
    \end{aligned}
$$

The third equality is the change-of-variables $u=x^{2} / 2$ and the final is Definition A.20.

**Note (printed slip).** The third line of the display in the proof prints the differential as $d t$. Read $d u$: after the change of variables $u=x^{2}/2$ the integral is $\int _ {0}^{\infty} u^{(r-1)/2} \exp(-u)\thinspace du$, which is $\Gamma\left(\frac{r+1}{2}\right)$ by Definition A.20.

**Note (addendum).** Mathematical completion: In the third line of the printed proof, the dummy differential is misprinted as $d t$ and should read $d u$. Explicitly, on $(0, \infty)$ the substitution $u = x^{2}/2$ ($x = (2u)^{1/2}$) is a smooth strictly increasing bijection onto $(0, \infty)$ with Jacobian $dx = (2u)^{-1/2}\thinspace du = 2^{-1/2}u^{-1/2}\thinspace du$, so $x^{r}\thinspace dx = 2^{(r-1)/2}u^{(r-1)/2}\thinspace du$; multiplying by $\sqrt{2}/\sqrt{\pi}$ yields $\frac{2^{r/2}}{\sqrt{\pi}}\int _ {0}^{\infty}u^{(r+1)/2 - 1}e^{-u}\thinspace du = \frac{2^{r/2}}{\sqrt{\pi}}\Gamma\bigl(\frac{r + 1}{2}\bigr)$ by `Definition A.20` (`hansen_2022_econometrics :: Theorem 5.1`). Crucially, $(r + 1)/2 \gt 0$ holds if and only if $r \gt -1$ (not merely $r \gt 0$), so the exact same formula establishes $𝔼\vert Z\vert^{r} \lt \infty$ for every real $r \gt -1$ (including $r = 0$ via $\Gamma(1/2) = \sqrt{\pi}$ in `Theorem A.28`), whereas for $r \le -1$ comparison on $(0, 1)$ gives $𝔼\vert Z\vert^{r} \ge 2\phi(1)\int _ {0}^{1}x^{r}\thinspace dx = +\infty$ (the univariate $k = 1$ threshold case of Kinal's OLS moment theorem in `hansen_2022_econometrics :: Theorem 5.5`).

**Note.** Section 5.3 Moments of the Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 52-58; proof lines 369-380; manuscript p. 114.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L144-L190). Also: [`theorem_5_4_of_neg_one_lt`](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L192-L235), [`theorem_5_4_not_integrable_of_le_neg_one`](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L237-L266)

---

### Theorem 5.5

**Depends on:** Definition 5.1, Result (5.2 standard normal symmetry), Exercise 5.3

**Regime.** Standard normal variable. No additional moment condition is stated.

**Delivers.** Zero expectation and unit variance.

**Statement.**
**Theorem 5.5** The mean and variance of $Z \sim \mathrm{\nobreakspace N}(0,1)$ are $𝔼[Z]=0$ and $\mathop{\mathrm{var}}\nolimits[Z]=1$.

**Proof.**
Since the density is symmetric about zero all odd moments are zero. The density is normalized so that $\mathop{\mathrm{var}}\nolimits[Z]=1$. See Exercise 5.3.

**Note (addendum).** Mathematical completion: Concluding $𝔼[Z^{2k-1}] = 0$ from density symmetry (`Result (2.20 odd moments under symmetry)`) requires establishing absolute integrability $𝔼\vert Z\vert^{2k-1} \lt \infty$ first (counterexample: a standard Cauchy variable in `Theorem 5.24` has an even density yet $𝔼\vert T\vert = +\infty$); here `Theorem 5.4` at $r = 2k - 1$ gives $𝔼\vert Z\vert^{2k-1} \lt \infty$ for all integers $k \ge 1$ (in particular $𝔼\vert Z\vert = \sqrt{2/\pi} \lt \infty$), after which $u = -x$ gives $\int _ {-\infty}^{0}x\phi(x)\thinspace dx = -\int _ {0}^{\infty}u\phi(u)\thinspace du$ and $𝔼[Z] = 0$ (`hansen_2022_econometrics :: Theorem 5.1`). For the omitted proof that $𝔼[Z^{2}] = 1$, using $\phi'(x) = -x\phi(x)$ and `Theorem A.21` on $[-A, A]$ gives $\int _ {-A}^{A}x^{2}\phi(x)\thinspace dx = \int _ {-A}^{A}x(-\phi'(x))\thinspace dx = [-x\phi(x)] _ {-A}^{A} + \int _ {-A}^{A}\phi(x)\thinspace dx$ (the $f(x) = x$ instance of Stein's Gaussian integration-by-parts identity $𝔼[Z f(Z)] = 𝔼[f'(Z)]$ in Chen, Goldstein, and Shao (2011, Lemma 2.1)); since $\lim _ {A \to \infty}A\phi(A) = 0$ and $\int _ {-\infty}^{\infty}\phi(x)\thinspace dx = 1$ (`Theorem 5.1`), letting $A \to \infty$ via `Theorem A.26` yields $𝔼[Z^{2}] = 1$ (equivalently, `Theorem 5.4` at $r = 2$ with items 2 and 5 of `Theorem A.28` gives $\frac{2}{\sqrt{\pi}}\Gamma(\frac{3}{2}) = \frac{2}{\sqrt{\pi}}\cdot\frac{1}{2}\sqrt{\pi} = 1$), so $\mathop{\mathrm{var}}\nolimits[Z] = 𝔼[Z^{2}] - (𝔼[Z])^{2} = 1$.

**Note.** The paragraph immediately before the theorem invokes symmetry for the mean and cites Exercise 5.3 for the second moment. Exercise 5.3 is marked UNVERIFIED and supplies the requested second-moment calculation. Section 5.3 Moments of the Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 64-64; proof lines 62-62; manuscript p. 114.

**Note (references).** (1) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L268-L272)

---

### Theorem 5.6

**Depends on:** Definition 5.1, Theorem 5.4, Definition A.9

**Regime.** Standard normal variable and positive integer m. No additional moment condition is stated.

**Delivers.** Even moments in double-factorial form.

**Statement.**
**Theorem 5.6** For any positive integer $m, 𝔼\left[Z^{2 m}\right]=(2 m-1)!!$

**Proof.**
From Theorem 5.4 or by sequential integration by parts we can calculate the even moments of $Z$.

**Note (addendum).** Mathematical completion: Executing both sketched proof routes rigorously (`hansen_2022_econometrics :: Theorem 5.1`): (1) *Via `Theorem 5.4`*: Setting $r = 2m$ ($m \in ℤ _ {\ge 1}$) in `Theorem 5.4` gives $𝔼[Z^{2m}] = \frac{2^{m}}{\sqrt{\pi}}\Gamma\bigl(m + \frac{1}{2}\bigr)$, and iterating item 2 of `Theorem A.28` $m$ times from $\Gamma(1/2) = \sqrt{\pi}$ (item 5 of `Theorem A.28`) together with `Definition A.9` yields $\Gamma\bigl(m + \frac{1}{2}\bigr) = \bigl(m - \frac{1}{2}\bigr)\bigl(m - \frac{3}{2}\bigr)\cdots\frac{1}{2}\Gamma\bigl(\frac{1}{2}\bigr) = \frac{(2m - 1)!!}{2^{m}}\sqrt{\pi}$, whence $𝔼[Z^{2m}] = (2m - 1)!!$. (2) *Via Gaussian integration by parts* (Chen, Goldstein, and Shao (2011, Lemma 2.1)): Using $\phi'(x) = -x\phi(x)$ and $\lim _ {\vert x\vert \to \infty}x^{2m-1}\phi(x) = 0$, applying `Theorem A.21` on $[-A, A]$ and letting $A \to \infty$ gives $𝔼[Z^{2m}] = \int _ {-\infty}^{\infty}x^{2m-1}(-\phi'(x))\thinspace dx = (2m - 1)𝔼[Z^{2m-2}]$ for $m \ge 1$, which by induction from $𝔼[Z^{0}] = 1$ (`Theorem 5.1`) yields $(2m - 1)(2m - 3)\cdots 1 = (2m - 1)!!$ (also matching the coefficient of $t^{2m}/(2m)!$ in $M _ {Z}(t) = \exp(t^{2}/2) = \sum _ {m=0}^{\infty}\frac{t^{2m}}{2^{m}m!}$ from `Theorem 5.3`, since $\frac{(2m)!}{2^{m}m!} = (2m - 1)!!$).

**Note.** The preceding sentence gives two routes to the formula, using Theorem 5.4 or repeated integration by parts. Section 5.3 Moments of the Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 68-68; proof lines 66-66; manuscript p. 114.

**Note (references).** (1) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L274-L290)

---

### Result (5.4 standard normal cumulants)

**Depends on:** Definition 5.1, Theorem 5.3

**Regime.** Standard normal variable with cumulants defined from the logarithm of its MGF. No additional moment condition is stated.

**Delivers.** Unit second cumulant and vanishing cumulants of every other order.

**Statement.**
We thus find that the cumulants of the standard normal distribution are

$$
    \begin{aligned}
    & \kappa _ {2}=1 \cr
    & \kappa _ {j}=0, \quad j \neq 2 .
    \end{aligned}
$$

Thus the normal distribution has the special property that all cumulants except the second are zero.

**Proof.**
Recall that the cumulants are polynomial functions of the moments and can be found by a power series expansion of the cumulant generating function, the latter the natural log of the MGF. Since the MGF of $Z \sim \mathrm{\nobreakspace N}(0,1)$ is $M(t)=\exp \left(t^{2} / 2\right)$ the cumulant generating function is $K(t)=t^{2} / 2$ which has no further power series expansion.

**Note (addendum).** Mathematical completion: Under `Definition (2.24 cumulants)`, cumulants $\kappa _ {j} = K^{(j)}(0)$ are indexed over integers $j \ge 1$ (with $K(0) = \log M(0) = 0$); since $M(t) = \exp(t^{2}/2) \gt 0$ for all $t \in ℝ$ (`Theorem 5.3` at $\mu = 0, \sigma = 1$), $K(t) = \log M(t) = t^{2}/2$ is an exact quadratic monomial on $ℝ$, so $\kappa _ {1} = K'(0) = 0$, $\kappa _ {2} = K''(0) = 1$, and $\kappa _ {j} = K^{(j)}(0) = 0$ for all integers $j \ge 3$. Note that the closing sentence ('all cumulants except the second are zero') requires $\mu = 0$: for a general $X \sim \mathrm{N}(\mu, \sigma^{2})$ (${\sigma \ge 0}$), $K _ {X}(t) = \mu t + \frac{1}{2}\sigma^{2}t^{2}$ gives $\kappa _ {1} = \mu$, $\kappa _ {2} = \sigma^{2}$, and $\kappa _ {j} = 0$ for all $j \ge 3$ (the vanishing of higher cumulants $j \ge 3$ underlies the normal baseline of the Edgeworth expansion in `Definition (9.8 Edgeworth expansion)` and Bobkov, Chistyakov, and Götze (2023, Proposition 4.7.1), and by Marcinkiewicz (1939) normal laws are the only probability distributions on $ℝ$ whose cumulant generating function is a polynomial).

**Note.** The preceding sentences expand the logarithm of the standard normal MGF. Section 5.4 Normal Cumulants. Source passage: Ch_05/Ch_05.md, lines 75-84; proof lines 74-74; manuscript p. 114.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9) (2) Marcinkiewicz, Józef (1939): “Sur une propriété de la loi de Gauss,” *Mathematische Zeitschrift*, 44, 612-618. · [DOI 10.1007/bf01210677](https://doi.org/10.1007/bf01210677)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L292-L328)

---

### Definition 5.3

**Depends on:** Definition 5.1, Definition (5.2 standard normal distribution function)

**Statement.**
**Definition 5.3** The function $\lambda(x)=\phi(x) / \Phi(x)$ is $\text{called}{ }^{1}$ the **inverse Mills ratio**.

**Note (addendum).** Mathematical completion: Because $\phi(x) \gt 0$ and $\Phi(x) = \int _ {-\infty}^{x}\phi(u)\thinspace du \in (0, 1)$ for every $x \in ℝ$ with $\phi, \Phi \in C^{\infty}(ℝ)$ (`Definition (5.2 standard normal distribution function)`), the inverse Mills ratio $\lambda = \phi/\Phi : ℝ \to (0, \infty)$ is everywhere well-defined (no division by zero at any finite $x$) and infinitely differentiable on $ℝ$, matching the identical convention $\lambda(x) = \phi(x)/\Phi(x)$ in `hansen_2022_econometrics :: Definition (25.5 log-link derivatives and inverse Mills ratio)` and `hansen_2022_econometrics :: Definition (27.3 inverse Mills ratio)` (note that some selection texts instead call the upper-tail hazard rate $h(x) := \phi(x)/(1 - \Phi(x)) = \lambda(-x)$ the inverse Mills ratio).

**Note.** Footnote 1 on folio 116 reads “The function $\phi(x) /(1-\Phi(x))$ is also often called the inverse Mills ratio.” Section 5.6 Truncated and Censored Normal Distributions. Source passage: Ch_05/Ch_05.md, lines 139-139; manuscript p. 116.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 5.7

**Depends on:** Definition 5.3

**Regime.** Standard normal inverse Mills ratio on the real line, with item-specific sign restrictions on x. No additional moment condition is stated.

**Delivers.** Reflection, positivity, bounds, derivative, monotonicity, and convexity of the inverse Mills ratio.

**Statement.**
**Theorem 5.7 Properties of the Inverse Mills Ratio**.

1. $\lambda(-x)=\phi(x) /(1-\Phi(x))$
2. $\lambda(x)\gt0$ for $x \in ℝ$
3. $\lambda(0)=\sqrt{2 / \pi}$
4. For $x\gt0, \lambda(x)\lt\sqrt{2 / \pi} \exp \left(-x^{2} / 2\right)$
5. For $x\lt0,0\lt x+\lambda(x)\lt1$
6. For $x \in ℝ, \lambda(x)\lt1+\vert x\vert$
7. $\lambda^{\prime}(x)=-\lambda(x)(x+\lambda(x))$ satisfies $-1\lt\lambda^{\prime}(x)\lt0$
8. $\lambda(x)$ is strictly decreasing and convex on $ℝ$.

**Proof.** Not proved in source. The book says: "We do not provide a proof as these results are not essential."

**Note (addendum).** Mathematical completion (omitted proof of parts 1–8): (1) By `Result (5.2 standard normal symmetry)`, $\phi(-x) = \phi(x)$ and $\Phi(-x) = 1 - \Phi(x) \gt 0$, so $\lambda(-x) = \phi(x)/(1 - \Phi(x))$. (2)–(3) Since $\phi(x) \gt 0$ and $\Phi(x) \gt 0$ on $ℝ$, $\lambda(x) \gt 0$; at $x = 0$, $\phi(0) = (2\pi)^{-1/2}$ and $\Phi(0) = 1/2$ give $\lambda(0) = \sqrt{2/\pi}$. (4) For $x \gt 0$, $\Phi(x) \gt \Phi(0) = 1/2$, so $\lambda(x) = \phi(x)/\Phi(x) \lt 2\phi(x) = \sqrt{2/\pi}\exp(-x^{2}/2)$. (7) Differentiating $\lambda = \phi/\Phi$ via the quotient rule with $\Phi' = \phi$ and $\phi'(x) = -x\phi(x)$ gives $\lambda'(x) = \frac{-x\phi(x)\Phi(x) - \phi(x)^{2}}{\Phi(x)^{2}} = -\lambda(x)(x + \lambda(x))$ (`hansen_2022_econometrics :: Definition (27.3 inverse Mills ratio)`). For any $x \in ℝ$, let $U _ {x}$ have the upper-truncated standard normal density $p _ {x}(u) = \frac{\phi(u)}{\Phi(x)}\mathbb{1}\lbrace u \lt x\rbrace$; integrating $\phi'(u) = -u\phi(u)$ and $u^{2}\phi(u) = (-u\phi(u))' + \phi(u)$ on $(-\infty, x)$ via `Theorem A.20` and `Theorem A.21` gives $𝔼[U _ {x}] = -\lambda(x)$ and $𝔼[U _ {x}^{2}] = 1 - x\lambda(x)$, whence $\mathop{\mathrm{var}}\nolimits[U _ {x}] = 1 - x\lambda(x) - \lambda(x)^{2} = 1 + \lambda'(x)$. Because $U _ {x} \lt x$ on its support, $-\lambda(x) = 𝔼[U _ {x}] \lt x$, so $a(x) := x + \lambda(x) \gt 0$ and $\lambda'(x) = -\lambda(x)a(x) \lt 0$; because $p _ {x} \gt 0$ on $(-\infty, x)$ makes $U _ {x}$ nondegenerate, $1 + \lambda'(x) = \mathop{\mathrm{var}}\nolimits[U _ {x}] \gt 0$, proving $-1 \lt \lambda'(x) \lt 0$ (equivalently $0 \lt \lambda(x)(x + \lambda(x)) \lt 1$ and $(\log\Phi)''(x) = \lambda'(x) \lt 0$, which proves global concavity of the probit log-likelihood in `hansen_2022_econometrics :: Result (25.5 global concavity of probit and logit log-likelihoods)`). (5)–(6) Since $a'(x) = 1 + \lambda'(x) \gt 0$, $a(x) = x + \lambda(x)$ is strictly increasing on $ℝ$; hence for $x \lt 0$, $0 \lt x + \lambda(x) \lt a(0) = \sqrt{2/\pi} \lt 1$, proving (5) and $\lambda(x) \lt 1 - x = 1 + \vert x\vert$ for $x \lt 0$ (moreover, for $y = -x \gt 0$, Gordon's bound $\frac{y}{1 + y^{2}}\phi(y) \le 1 - \Phi(y) = \Phi(x) \le \frac{1}{y}\phi(y)$ (Chen, Goldstein, and Shao (2011, Equation (2.82)), in the proof of their Lemma 2.3) sharpens this to $0 \lt x + \lambda(x) \le (-x)^{-1}$), while for $x \ge 0$, $\lambda' \lt 0$ gives $\lambda(x) \le \lambda(0) = \sqrt{2/\pi} \lt 1 \le 1 + \vert x\vert$, proving (6). (8) Strict decrease holds since $\lambda' \lt 0$. For strict convexity (Sampford (1953)), set $b(x) := x + 2\lambda(x) = a(x) + \lambda(x) \gt 0$ and $\psi(x) := a(x)b(x) - 1$, so $\lambda''(x) = (-\lambda a)'(x) = \lambda(x)a(x)^{2} - \lambda(x)(1 - \lambda(x)a(x)) = \lambda(x)\psi(x)$. Using $a' = 1 - \lambda a$, $b' = 1 - 2\lambda a$, and $\lambda = b - a$ gives the exact differential identity $\psi'(x) = (1 - \lambda a)b + a(1 - 2\lambda a) = 2a(x)^{3} - (2a(x) + \lambda(x))\psi(x)$. Integrating $1 - \Phi(y) = \int _ {y}^{\infty}u^{-1}(-u\phi(u))\thinspace du$ by parts three times for $y = -x \gt 1$ gives $\phi(y)(y^{-1} - y^{-3}) \lt 1 - \Phi(y) \lt \phi(y)(y^{-1} - y^{-3} + 3y^{-5})$, whence $\lambda(-y) = y + y^{-1} + O(y^{-3})$, $a(-y) = y^{-1} + O(y^{-3})$, $b(-y) = y + O(y^{-1})$, and $\lim _ {x \to -\infty}\psi(x) = 0$. If $\psi(x _ {0}) \le 0$ for some $x _ {0} \in ℝ$, then since $2a^{3} \gt 0$ and $2a + \lambda \gt 0$ everywhere, $\psi' \gt 0$ holds at every point with ${\psi \le 0}$, forcing $\psi(x) \lt \psi(x _ {1}) \lt 0$ for some $x _ {1} \le x _ {0}$ and all $x \lt x _ {1}$, contradicting $\lim _ {x \to -\infty}\psi(x) = 0$; thus $\psi(x) \gt 0$ and $\lambda''(x) \gt 0$ on $ℝ$, so $\lambda$ is strictly convex (used in Olsen's Tobit concavity proof, `hansen_2022_econometrics :: Result (27.5 Olsen global concavity of reparameterized Tobit log-likelihood)`).

**Note.** Section 5.6 Truncated and Censored Normal Distributions. Source passage: Ch_05/Ch_05.md, lines 143-152; manuscript p. 116.

**Note (references).** (1) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Sampford, M. R. (1953): “Some inequalities on Mill’s ratio and related functions,” *The Annals of Mathematical Statistics*, 24, 130-132. · [DOI 10.1214/aoms/1177729093](https://doi.org/10.1214/aoms/1177729093)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L790-L900). Also: [`theorem_5_7_strictConvexOn`](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L902-L919)

---

### Definition (5.6 standardized truncation point)

**Depends on:** Definition 5.2

**Statement.**
For any trunction point $c$ define the standardized truncation point $c^{\ast}=(c-\mu) / \sigma$.

**Note (addendum).** Mathematical completion: Defining $c^{\ast} = (c - \mu)/\sigma$ requires a nondegenerate normal scale ${\sigma \gt 0}$ ($c, \mu \in ℝ$), since division by $\sigma$ is undefined in the degenerate case $\sigma = 0$ allowed by `Definition 5.2`.

**Note.** Section 5.6 Truncated and Censored Normal Distributions. Source passage: Ch_05/Ch_05.md, lines 154-154; manuscript p. 116.

---

### Theorem 5.8

**Depends on:** Definition 5.2, Definition 5.3, Definition (5.6 standardized truncation point), Exercise 5.2

**Regime.** Univariate normal with cutoff c and standardized cutoff c*. No additional moment condition is stated.

**Delivers.** One-sided truncation probabilities, truncated first moments, conditional means and variances.

**Statement.**
**Theorem 5.8 Moments of the Truncated Normal Distribution**. If $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ then for $c^{\ast}=(c-\mu) / \sigma$

1. $𝔼[\mathbb{1}\lbrace X\lt c\rbrace]=\Phi\left(c^{\ast}\right)$
2. $𝔼[\mathbb{1}\lbrace X\gt c\rbrace]=1-\Phi\left(c^{\ast}\right)$
3. $𝔼[X \mathbb{1}\lbrace X\lt c\rbrace]=\mu \Phi\left(c^{\ast}\right)-\sigma \phi\left(c^{\ast}\right)$
4. $𝔼[X \mathbb{1}\lbrace X\gt c\rbrace]=\mu\left(1-\Phi\left(c^{\ast}\right)\right)+\sigma \phi\left(c^{\ast}\right)$
5. $𝔼[X \mid X\lt c]=\mu-\sigma \lambda\left(c^{\ast}\right)$
6. $𝔼[X \mid X\gt c]=\mu+\sigma \lambda\left(-c^{\ast}\right)$
7. $\mathop{\mathrm{var}}\nolimits[X \mid X\lt c]=\sigma^{2}\left(1-c^{\ast} \lambda\left(c^{\ast}\right)-\lambda\left(c^{\ast}\right)^{2}\right)$
8. $\mathop{\mathrm{var}}\nolimits[X \mid X\gt c]=\sigma^{2}\left(1+c^{\ast} \lambda\left(-c^{\ast}\right)-\lambda\left(-c^{\ast}\right)^{2}\right)$.

**Proof.**
It is convenient to set $Z=(X-\mu) / \sigma$ which is standard normal with density $\phi(x)$, so that we have the decomposition $X=\mu+\sigma Z$.

For part 1 we note that $\mathbb{1}\lbrace X\lt c\rbrace=\mathbb{1}\left\lbrace Z\lt c^{\ast}\right\rbrace$. Then

$$
    𝔼[\mathbb{1}\lbrace X\lt c\rbrace]=𝔼\left[\mathbb{1}\left\lbrace Z\lt c^{\ast}\right\rbrace\right]=\Phi\left(c^{\ast}\right) .
$$

For part 2 note that $\mathbb{1}\lbrace X\gt c\rbrace=1-\mathbb{1}\lbrace X \leq c\rbrace$. Then

$$
    𝔼[\mathbb{1}\lbrace X\gt c\rbrace]=1-𝔼[\mathbb{1}\lbrace X \leq c\rbrace]=1-\Phi\left(c^{\ast}\right) .
$$

For part 3 we use the fact that $\phi^{\prime}(x)=-x \phi(x)$. (See Exercise 5.2.) Then

$$
    𝔼\left[Z \mathbb{1}\left\lbrace Z\lt c^{\ast}\right\rbrace\right]=\int _ {-\infty}^{c^{\ast}} z \phi(z) d z=-\int _ {-\infty}^{c^{\ast}} \phi^{\prime}(z) d z=-\phi\left(c^{\ast}\right) .
$$

Using this result, $X=\mu+\sigma Z$, and part 1

$$
    \begin{aligned}
    𝔼[X \mathbb{1}\lbrace X\lt c\rbrace] & =\mu 𝔼\left[\mathbb{1}\left\lbrace Z\lt c^{\ast}\right\rbrace\right]+\sigma 𝔼\left[Z \mathbb{1}\left\lbrace Z\lt c^{\ast}\right\rbrace\right] \cr
    & =\mu \Phi\left(c^{\ast}\right)-\sigma \phi\left(c^{\ast}\right)
    \end{aligned}
$$

as stated.

For part 4 we use part 3 and the fact that $𝔼[X \mathbb{1}\lbrace X\lt c\rbrace]+𝔼[X \mathbb{1}\lbrace X \geq c\rbrace]=\mu$ to deduce that

$$
    \begin{aligned}
    𝔼[X \mathbb{1}\lbrace X\gt c\rbrace] & =\mu-\left(\mu \Phi\left(c^{\ast}\right)-\sigma \phi\left(c^{\ast}\right)\right) \cr
    & =\mu\left(1-\Phi\left(c^{\ast}\right)\right)+\sigma \phi\left(c _ {\ast}\right) .
    \end{aligned}
$$

For part 5 note

$$
    ℙ[X\lt c]=ℙ\left[Z\lt c^{\ast}\right]=\Phi\left(c^{\ast}\right) .
$$

Then apply part 3 to find

$$
    𝔼[X \mid X\lt c]=\frac{𝔼[X \mathbb{1}\lbrace X\lt c\rbrace]}{ℙ[X\lt c]}=\mu-\sigma \frac{\phi\left(c^{\ast}\right)}{\Phi\left(c^{\ast}\right)}=\mu-\sigma \lambda\left(c^{\ast}\right)
$$

as stated.

For part 6, we have the similar calculation

$$
    𝔼[X \mid X\gt c]=\frac{𝔼[X \mathbb{1}\lbrace X\gt c\rbrace]}{ℙ[X\gt c]}=\mu+\sigma \frac{\phi\left(c^{\ast}\right)}{1-\Phi\left(c^{\ast}\right)}=\mu+\sigma \lambda\left(-c^{\ast}\right) .
$$

For part 7 first observe that if we replace $c$ with $c^{\ast}$ the answer will be invariant to $\mu$ and proportional to $\sigma^{2}$. Thus without loss of generality we make the calculation for $Z \sim \mathrm{\nobreakspace N}(0,1)$ instead of $X$. Using $\phi^{\prime}(x)=-x \phi(x)$ and integration by parts we find

$$
    𝔼\left[Z^{2} \mathbb{1}\left\lbrace Z\lt c^{\ast}\right\rbrace\right]=\int _ {-\infty}^{c^{\ast}} x^{2} \phi(x) d x=-\int _ {-\infty}^{c^{\ast}} x \phi^{\prime}(x) d x=\Phi\left(c^{\ast}\right)-c^{\ast} \phi\left(c^{\ast}\right) . \qquad (5.1)
$$

The truncated variance is

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits\left[Z \mid Z\lt c^{\ast}\right] & =\frac{𝔼\left[Z^{2} \mathbb{1}\left\lbrace Z\lt c^{\ast}\right\rbrace\right]}{ℙ\left[Z\lt c^{\ast}\right]}-\left(𝔼\left[Z \mid Z\lt c^{\ast}\right]\right)^{2} \cr
    & =1-c^{\ast} \frac{\phi\left(c^{\ast}\right)}{\Phi\left(c^{\ast}\right)}-\left(\frac{\phi\left(c^{\ast}\right)}{\Phi\left(c^{\ast}\right)}\right)^{2} \cr
    & =1-c^{\ast} \lambda\left(c^{\ast}\right)-\lambda\left(c^{\ast}\right)^{2} .
    \end{aligned}
$$

Scaled by $\sigma^{2}$ this is the stated result. Part 8 follows by a similar calculation.

**Note (printed slip).** In the proof of part 4 the last line of the display prints $\sigma\phi(c _ {\ast})$, with the star as a subscript. Read $\sigma\phi(c^{\ast})$, with the standardized truncation point $c^{\ast}$ of the statement.

**Note (addendum).** The paragraph after the theorem says that truncation reduces the variance “so long as truncation affects less than half of the original distribution” and that “the variance increases at sufficiently high truncation levels”. Parts 7 and 8 say otherwise. By part 7 of Theorem 5.7 they are $\mathop{\mathrm{var}}\nolimits[X \mid X\lt c]=\sigma^{2}\left(1+\lambda^{\prime}(c^{\ast})\right)$ and $\mathop{\mathrm{var}}\nolimits[X \mid X\gt c]=\sigma^{2}\left(1+\lambda^{\prime}(-c^{\ast})\right)$ with $-1\lt\lambda^{\prime}\lt0$, so the truncated variance lies strictly between ${0}$ and $\sigma^{2}$ for every finite $c$; and since $\lambda$ is convex (part 8 of Theorem 5.7) it becomes smaller, not larger, as more of the distribution is cut off.

**Note (addendum).** Mathematical completion: Requires ${\sigma \gt 0}$ ($c, \mu \in ℝ$) so that $c^{\ast} = (c - \mu)/\sigma$ and $Z = (X - \mu)/\sigma \sim \mathrm{N}(0, 1)$ are well-defined and the conditioning events have strictly positive probability $ℙ(X \lt c) = \Phi(c^{\ast}) \gt 0$ and $ℙ(X \gt c) = 1 - \Phi(c^{\ast}) \gt 0$ for every $c \in ℝ$ (in the second line of the part 4 proof display, $\sigma\phi(c _ {\ast})$ is a typo for $\sigma\phi(c^{\ast}){}$). Continuity of the normal law gives $ℙ(X = c) = 0$, justifying replacing $\le$ and $\ge$ with $\lt$ and $\gt$ in parts 2 and 4; in parts 3 and 7, evaluating the improper integrals via `Theorem A.20` and `Theorem A.21` uses $\lim _ {\vert z\vert \to \infty}\phi(z) = 0$ and $\lim _ {\vert x\vert \to \infty}x\phi(x) = 0$, together with affine scaling $\mathop{\mathrm{var}}\nolimits[\mu + \sigma Z \mid Z \lt c^{\ast}] = \sigma^{2}\mathop{\mathrm{var}}\nolimits[Z \mid Z \lt c^{\ast}]$ under the conditional probability measure $ℙ(\cdot \mid Z \lt c^{\ast})$. For the omitted proof of part 8, set $\widetilde{Z} = -Z \sim \mathrm{N}(0, 1)$ (`Result (5.2 standard normal symmetry)`), so $\lbrace X \gt c\rbrace = \lbrace\widetilde{Z} \lt -c^{\ast}\rbrace$ and $X = \mu - \sigma\widetilde{Z}$; applying part 7 to $\widetilde{Z}$ at cutoff $-c^{\ast}$ yields $\mathop{\mathrm{var}}\nolimits[X \mid X \gt c] = \sigma^{2}\mathop{\mathrm{var}}\nolimits[\widetilde{Z} \mid \widetilde{Z} \lt -c^{\ast}] = \sigma^{2}(1 - (-c^{\ast})\lambda(-c^{\ast}) - \lambda(-c^{\ast})^{2}) = \sigma^{2}(1 + c^{\ast}\lambda(-c^{\ast}) - \lambda(-c^{\ast})^{2})$. Crucially, by parts 7–8 of `Theorem 5.7` (Sampford (1953)), $1 - c^{\ast}\lambda(c^{\ast}) - \lambda(c^{\ast})^{2} = 1 + \lambda'(c^{\ast}) \in (0, 1)$ and $\frac{d}{dc^{\ast}}\mathop{\mathrm{var}}\nolimits[X \mid X \lt c] = \sigma^{2}\lambda''(c^{\ast}) \gt 0$ for all $c^{\ast} \in ℝ$, so truncation **strictly reduces variance** ($0 \lt \mathop{\mathrm{var}}\nolimits[X \mid X \lt c] \lt \sigma^{2}$ and $0 \lt \mathop{\mathrm{var}}\nolimits[X \mid X \gt c] \lt \sigma^{2}$) at *every* finite cutoff $c \in ℝ$, with $\mathop{\mathrm{var}}\nolimits[X \mid X \lt c] \downarrow 0$ as $c^{\ast} \to -\infty$ and $\mathop{\mathrm{var}}\nolimits[X \mid X \gt c] \downarrow 0$ as $c^{\ast} \to +\infty$ (correcting the post-theorem commentary; parts 4, 6, and 8 directly underpin the Tobit and Heckman selection formulas in `hansen_2022_econometrics :: Result (27.3 censored and truncated conditional means)`, `hansen_2022_econometrics :: Result (27.9 sample selection CEF under normal selection error)`, and `hansen_2022_econometrics :: Result (27.10 selected sample CEF in Heckman model)`).

**Note.** The proof uses the density derivative from Exercise 5.2, which is marked UNVERIFIED. Section 5.6 Truncated and Censored Normal Distributions. Source passage: Ch_05/Ch_05.md, lines 156-165; proof lines 382-458; manuscript p. 116.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Sampford, M. R. (1953): “Some inequalities on Mill’s ratio and related functions,” *The Annals of Mathematical Statistics*, 24, 130-132. · [DOI 10.1214/aoms/1177729093](https://doi.org/10.1214/aoms/1177729093)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L934-L1114)

---

### Definition (5.6 censoring from below)

**Depends on:** none

**Statement.**
We now consider censoring. For any random variable $X$ we define **censoring from below** as

$$
    X _ {\ast}=\left\lbrace\begin{array}{ll}
    X & \text { if } X \geq c \cr
    c & \text { if } X\lt c
    \end{array} .\right.
$$

**Note (addendum).** Mathematical completion: Because $x \mapsto \max(x, c) = c\mathbb{1}\lbrace x \lt c\rbrace + x\mathbb{1}\lbrace x \ge c\rbrace$ is ${1}$-Lipschitz on $ℝ$, $X _ {\ast} = \max(X, c)$ is Borel measurable for every real-valued random variable $X$ and $c \in ℝ$ (`Result (2.22 distribution and mean under censoring)`). When $X \sim \mathrm{N}(\mu, \sigma^{2})$ with ${\sigma \gt 0}$ and $c^{\ast} = (c - \mu)/\sigma$, the law $ℙ _ {X _ {\ast}}$ on $([c, \infty), ℬ([c, \infty)))$ is neither purely discrete nor Lebesgue-absolutely continuous, but has Lebesgue decomposition $\Phi(c^{\ast})\delta _ {c} + [\sigma^{-1}\phi((x - \mu)/\sigma)\mathbb{1} _ {(c, \infty)}(x)]\thinspace dx$, i.e., Radon–Nikodym density $f _ {X _ {\ast}}(x) = \Phi(c^{\ast})\mathbb{1}\lbrace x = c\rbrace + \sigma^{-1}\phi((x - \mu)/\sigma)\mathbb{1}\lbrace x \gt c\rbrace$ with respect to the $\sigma$-finite dominating measure $\delta _ {c} + \lambda _ {\mathrm{Leb}}\vert _ {(c, \infty)}$ (`hansen_2022_econometrics :: Definition (27.2 Tobit regression model)`).

**Note.** Section 5.6 Truncated and Censored Normal Distributions. Source passage: Ch_05/Ch_05.md, lines 171-178; manuscript p. 117.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (5.6 censoring from above)

**Depends on:** none

**Statement.**
We define **censoring from above** as

$$
    X^{\ast}= \begin{cases}X & \text { if } X \leq c \cr c & \text { if } X\gt c .\end{cases}
$$

**Note (addendum).** Mathematical completion: Because $x \mapsto \min(x, c) = -\max(-x, -c)$ is ${1}$-Lipschitz on $ℝ$, $X^{\ast} = \min(X, c)$ is Borel measurable and satisfies the exact reflection duality $X^{\ast} = -(-X) _ {\ast}$ at threshold $-c$. When $X \sim \mathrm{N}(\mu, \sigma^{2})$ with ${\sigma \gt 0}$ and $c^{\ast} = (c - \mu)/\sigma$, $ℙ _ {X^{\ast}}$ on $((-\infty, c], ℬ((-\infty, c]))$ has Lebesgue decomposition $(1 - \Phi(c^{\ast}))\delta _ {c} + [\sigma^{-1}\phi((x - \mu)/\sigma)\mathbb{1} _ {(-\infty, c)}(x)]\thinspace dx$ with Radon–Nikodym density $f _ {X^{\ast}}(x) = (1 - \Phi(c^{\ast}))\mathbb{1}\lbrace x = c\rbrace + \sigma^{-1}\phi((x - \mu)/\sigma)\mathbb{1}\lbrace x \lt c\rbrace$ relative to $\delta _ {c} + \lambda _ {\mathrm{Leb}}\vert _ {(-\infty, c)}$ (`hansen_2022_econometrics :: Definition (27.2 Tobit regression model)`).

**Note.** Here X is a random variable and c is the censoring cutoff from the preceding definition. Section 5.6 Truncated and Censored Normal Distributions. Source passage: Ch_05/Ch_05.md, lines 180-184; manuscript p. 117.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 5.9

**Depends on:** Definition 5.2, Definition (5.6 standardized truncation point), Definition (5.6 censoring from below), Definition (5.6 censoring from above), Theorem 5.8

**Regime.** Univariate normal censored from above or below at a fixed cutoff c. No additional moment condition is stated.

**Delivers.** Means and variances after censoring from either direction, subject to the remark on part 4.

**Statement.**
**Theorem 5.9 Moments of the Censored Normal Distribution**. If $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ then for $c^{\ast}=(c-\mu) / \sigma$

1. $𝔼\left[X^{\ast}\right]=\mu+\sigma c^{\ast}\left(1-\Phi\left(c^{\ast}\right)\right)-\sigma \phi\left(c^{\ast}\right)$
2. $𝔼\left[X _ {\ast}\right]=\mu+\sigma c^{\ast} \Phi\left(c^{\ast}\right)+\sigma \phi\left(c^{\ast}\right)$
3. $\mathop{\mathrm{var}}\nolimits\left[X^{\ast}\right]=\sigma^{2}\left(1+\left(c^{\ast 2}-1\right)\left(1-\Phi\left(c^{\ast}\right)\right)-c^{\ast} \phi\left(c^{\ast}\right)-\left(c^{\ast}\left(1-\Phi\left(c^{\ast}\right)\right)-\phi\left(c^{\ast}\right)\right)^{2}\right)$
4. $\mathop{\mathrm{var}}\nolimits\left[X _ {\ast}\right]=\sigma^{2}\left(1+\left(c^{\ast 2}-1\right)\left(1-\Phi\left(c^{\ast}\right)\right)-c^{\ast} \phi\left(c^{\ast}\right)-\left(c^{\ast} \Phi\left(c^{\ast}\right)+\phi\left(c^{\ast}\right)\right)^{2}\right)$.

**Proof.**
We can write $X^{\ast}=c \mathbb{1}\lbrace X\gt c\rbrace+X \mathbb{1}\lbrace X \leq c\rbrace$. Thus

$$
    \begin{aligned}
    𝔼\left[X^{\ast}\right] & =c 𝔼[\mathbb{1}\lbrace X\gt c\rbrace]+𝔼[X \mathbb{1}\lbrace X \leq c\rbrace] \cr
    & =c\left(1-\Phi\left(c^{\ast}\right)\right)+\mu \Phi\left(c^{\ast}\right)-\sigma \phi\left(c^{\ast}\right) \cr
    & =\mu+c\left(1-\Phi\left(c^{\ast}\right)\right)-\mu\left(1-\Phi\left(c^{\ast}\right)\right)-\sigma \phi\left(c _ {\ast}\right) \cr
    & =\mu+\sigma c^{\ast}\left(1-\Phi\left(c^{\ast}\right)\right)-\sigma \phi\left(c^{\ast}\right)
    \end{aligned}
$$

as stated in part 1. Similarly $X _ {\ast}=c \mathbb{1}\lbrace X\lt c\rbrace+X \mathbb{1}\lbrace X \geq c\rbrace$. Thus

$$
    \begin{aligned}
    𝔼\left[X _ {\ast}\right] & =c 𝔼[\mathbb{1}\lbrace X\lt c\rbrace]+𝔼[X \mathbb{1}\lbrace X \geq c\rbrace] \cr
    & =c \Phi\left(c^{\ast}\right)+\mu\left(1-\Phi\left(c^{\ast}\right)\right)+\sigma \phi\left(c^{\ast}\right) \cr
    & =\mu+\sigma c^{\ast} \Phi\left(c^{\ast}\right)+\sigma \phi\left(c^{\ast}\right)
    \end{aligned}
$$

as stated in part 2.

For part 3 first observe that if we replace $c$ with $c^{\ast}$ the answers will be invariant to $\mu$ and proportional to $\sigma^{2}$. Thus without loss of generality we make the calculation for $Z \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ instead of $X$. We calculate that

$$
    \begin{aligned}
    𝔼\left[Z^{\ast 2}\right] & =c^{\ast 2} 𝔼\left[\mathbb{1}\left\lbrace Z\gt c^{\ast}\right\rbrace\right]+𝔼\left[Z^{2} \mathbb{1}\left\lbrace Z \leq c^{\ast}\right\rbrace\right] \cr
    & =c^{\ast 2}\left(1-\Phi\left(c^{\ast}\right)\right)+\Phi\left(c^{\ast}\right)-c^{\ast} \phi\left(c^{\ast}\right) .
    \end{aligned}
$$

Thus

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits\left[Z^{\ast}\right] & =𝔼\left[Z^{\ast 2}\right]-\left(𝔼\left[Z^{\ast}\right]\right)^{2} \cr
    & =c^{\ast 2}\left(1-\Phi\left(c^{\ast}\right)\right)+\Phi\left(c^{\ast}\right)-c^{\ast} \phi\left(c^{\ast}\right)-\left(c^{\ast}\left(1-\Phi\left(c^{\ast}\right)\right)-\phi\left(c^{\ast}\right)\right)^{2} \cr
    & =1+\left(c^{\ast 2}-1\right)\left(1-\Phi\left(c^{\ast}\right)\right)-c^{\ast} \phi\left(c^{\ast}\right)-\left(c^{\ast}\left(1-\Phi\left(c^{\ast}\right)\right)-\phi\left(c^{\ast}\right)\right)^{2}
    \end{aligned}
$$

which is part 3. Part 4 follows by a similar calculation.

**Note (printed slip).** In the derivation of $𝔼[X^{\ast}]$ the third line of the display prints $-\sigma\phi(c _ {\ast})$, with the star as a subscript. Read $-\sigma\phi(c^{\ast})$.

**Note (printed slip).** The proof of part 3 says that the calculation is made “for $Z \sim \mathrm{N}(\mu,\sigma^{2})$ instead of $X$”. Read $Z \sim \mathrm{N}(0,1)$: the display that follows uses $𝔼\left[Z^{2}\mathbb{1}\lbrace Z \leq c^{\ast}\rbrace\right]=\Phi(c^{\ast})-c^{\ast}\phi(c^{\ast})$, which holds for the standard normal, and the same step in the proof of Theorem 5.8 (part 7) prints $\mathrm{N}(0,1)$.

**Note (addendum).** Part 4 is false as printed. It reads $\mathop{\mathrm{var}}\nolimits[X _ {\ast}]=\sigma^{2}\left(1+(c^{\ast2}-1)(1-\Phi(c^{\ast}))-c^{\ast}\phi(c^{\ast})-\left(c^{\ast}\Phi(c^{\ast})+\phi(c^{\ast})\right)^{2}\right)$, which repeats the terms $(c^{\ast2}-1)(1-\Phi(c^{\ast}))-c^{\ast}\phi(c^{\ast})$ of part 3. The calculation of the proof, done for censoring from below, gives $\mathop{\mathrm{var}}\nolimits[X _ {\ast}]=\sigma^{2}\left(1+(c^{\ast2}-1)\Phi(c^{\ast})+c^{\ast}\phi(c^{\ast})-\left(c^{\ast}\Phi(c^{\ast})+\phi(c^{\ast})\right)^{2}\right)$. At $\mu=0$, $\sigma=1$, $c=1$ the printed expression is about $-0.42$, which cannot be a variance; the corrected one is about ${0.07}$. Parts 1 to 3 are correct as printed.

**Note (addendum).** Mathematical completion: Requires ${\sigma \gt 0}$ ($c, \mu \in ℝ$) so $c^{\ast} = (c - \mu)/\sigma$ is well-defined and $ℙ(X = c) = 0$ (ensuring $𝔼[X\mathbb{1}\lbrace X \le c\rbrace] = 𝔼[X\mathbb{1}\lbrace X \lt c\rbrace]$ and $𝔼[Z^{2}\mathbb{1}\lbrace Z \le c^{\ast}\rbrace] = 𝔼[Z^{2}\mathbb{1}\lbrace Z \lt c^{\ast}\rbrace]$ when applying `Theorem 5.8` and (5.1), with the printed slips $-\sigma\phi(c _ {\ast}) \mapsto -\sigma\phi(c^{\ast})$ and $Z \sim \mathrm{N}(\mu, \sigma^{2}) \mapsto Z \sim \mathrm{N}(0, 1)$ noted above). Location invariance and $\sigma^{2}$-scaling of variance follow from $X^{\ast} = \min(\mu + \sigma Z, \mu + \sigma c^{\ast}) = \mu + \sigma\min(Z, c^{\ast}) = \mu + \sigma Z^{\ast}$ and $X _ {\ast} = \max(\mu + \sigma Z, \mu + \sigma c^{\ast}) = \mu + \sigma\max(Z, c^{\ast}) = \mu + \sigma Z _ {\ast}$ for $Z = (X - \mu)/\sigma \sim \mathrm{N}(0, 1)$. To supply the omitted derivation of the corrected part 4 formula (replacing the misprinted $(c^{\ast2} - 1)(1 - \Phi(c^{\ast})) - c^{\ast}\phi(c^{\ast})$, which gives negative values for $c^{\ast} \gt 0.65$): for $Z _ {\ast} = c^{\ast}\mathbb{1}\lbrace Z \lt c^{\ast}\rbrace + Z\mathbb{1}\lbrace Z \ge c^{\ast}\rbrace$, combining $𝔼[Z^{2}] = 1$ (`Theorem 5.5`) with (5.1) gives $𝔼[Z^{2}\mathbb{1}\lbrace Z \ge c^{\ast}\rbrace] = 1 - \Phi(c^{\ast}) + c^{\ast}\phi(c^{\ast})$, hence $𝔼[Z _ {\ast}^{2}] = c^{\ast2}\Phi(c^{\ast}) + 1 - \Phi(c^{\ast}) + c^{\ast}\phi(c^{\ast}) = 1 + (c^{\ast2} - 1)\Phi(c^{\ast}) + c^{\ast}\phi(c^{\ast})$; subtracting $(𝔼[Z _ {\ast}])^{2} = (c^{\ast}\Phi(c^{\ast}) + \phi(c^{\ast}))^{2}$ (from part 2) and multiplying by $\sigma^{2}$ yields $\mathop{\mathrm{var}}\nolimits[X _ {\ast}] = \sigma^{2}\bigl(1 + (c^{\ast2} - 1)\Phi(c^{\ast}) + c^{\ast}\phi(c^{\ast}) - (c^{\ast}\Phi(c^{\ast}) + \phi(c^{\ast}))^{2}\bigr)$, which also follows directly from part 3 applied to $-X \sim \mathrm{N}(-\mu, \sigma^{2})$ at cutoff $-c$ (where $(-c)^{\ast} = -c^{\ast}$ and $1 - \Phi(-c^{\ast}) = \Phi(c^{\ast}){}$). Furthermore, taking an independent copy $X' \sim \mathrm{N}(\mu, \sigma^{2})$ gives $2\mathop{\mathrm{var}}\nolimits[X _ {\ast}] = 𝔼[(\max(X, c) - \max(X', c))^{2}] \lt 𝔼[(X - X')^{2}] = 2\sigma^{2}$ because $\vert\max(x, c) - \max(x', c)\vert \le \vert x - x'\vert$ everywhere with strict inequality on the positive-probability event $\lbrace X \lt c \lt X'\rbrace$, proving $0 \lt \mathop{\mathrm{var}}\nolimits[X _ {\ast}] \lt \sigma^{2}$ and $0 \lt \mathop{\mathrm{var}}\nolimits[X^{\ast}] \lt \sigma^{2}$ for all $c \in ℝ$ (cf. `hansen_2022_econometrics :: Result (27.3 censored and truncated conditional means)` and `hansen_2022_econometrics :: Result (27.4 Greene BLP attenuation under normal regressors)`).

**Note.** Section 5.6 Truncated and Censored Normal Distributions. Source passage: Ch_05/Ch_05.md, lines 188-193; proof lines 460-502; manuscript p. 117.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L1181-L1301)

---

[Next part](part_02.md)
