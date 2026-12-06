[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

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
