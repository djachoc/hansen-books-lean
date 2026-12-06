[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Definition 5.2

**Depends on:** Definition 5.1

**Statement.**
**Definition 5.2** If $Z \sim \mathrm{\nobreakspace N}(0,1)$ and $X=\mu+\sigma Z$ for $\mu \in ℝ$ and ${\sigma \geq 0}$ then $X$ has the **normal distribution**, written $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$.

**Note (addendum).** Mathematical completion: Writing $X \sim \mathrm{N}(\mu, \sigma^{2})$ characterizes the Borel probability law $ℙ _ {X}$ on $(ℝ, ℬ(ℝ))$ as the pushforward of $\mathrm{N}(0, 1)$ under $z \mapsto \mu + \sigma z$ (`hansen_2022_econometrics :: Definition (5.2 univariate normal distribution)`), rather than requiring $X$ to be realized on the same probability space from a specific variable $Z$; moreover, for any ${\sigma \lt 0}$, $\mu + \sigma Z = \mu + \vert\sigma\vert(-Z) \sim \mathrm{N}(\mu, \sigma^{2})$ because $-Z \sim \mathrm{N}(0, 1)$ by `Result (5.2 standard normal symmetry)`. Crucially, allowing $\sigma = 0$ includes the degenerate normal law $\mathrm{N}(\mu, 0) = \delta _ {\mu}$ (Dirac point mass at $\mu$), which is singular with respect to Lebesgue measure on $ℝ$ and admits no Lebesgue density (hence ${\sigma \gt 0}$ is required in `Theorem 5.2`, whereas the MGF formula in `Theorem 5.3` and characteristic function $𝔼[\exp(itX)] = \exp(i\mu t - \frac{1}{2}\sigma^{2}t^{2})$ in Bass (2024, Proposition 16.5) unify both ${\sigma \gt 0}$ and $\sigma = 0$).

**Note.** Section 5.2 Univariate Normal. Source passage: Ch_05/Ch_05.md, lines 34-34; manuscript p. 113.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
