[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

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
