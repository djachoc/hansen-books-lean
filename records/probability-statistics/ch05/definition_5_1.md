[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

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
