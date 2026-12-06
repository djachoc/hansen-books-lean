[Probability and Statistics: records](../README.md) / [`examples_ch08`](README.md)

### Example (8.3 normal sample mean)

**Depends on:** Definition (8.3 centered and scaled sample mean)

**Statement.**
In most cases it is effectively impossible to calculate the exact distribution of $Z _ {n}$ even when $F$ is known, but there are some exceptions. The first (and notable) exception is when $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$. In this case we know that $Z _ {n} \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$. Since this distribution is not changing with $n$, it means that $\mathrm{N}\left(0, \sigma^{2}\right)$ is the asymptotic distribution of $Z _ {n}$.

**Note (addendum).** Mathematical completion: Exact finite-sample normality $Z _ n \sim \mathrm{N}(0, \sigma^2)$ requires $X _ 1, \dots, X _ n$ ($n \ge 1$) to be mutually independent as well as $\mathrm{N}(\mu, \sigma^2)$-distributed (if $X _ 1 = \dots = X _ n \sim \mathrm{N}(\mu, \sigma^2)$, then $Z _ n = \sqrt{n}(X _ 1 - \mu) \sim \mathrm{N}(0, n\sigma^2)$ fails to stabilize). Under i.i.d. sampling, stacking $X = (X _ 1, \dots, X _ n)^{\prime} \sim \mathrm{N}(\mu 𝟏 _ n, \sigma^2 𝑰 _ n)$ (`Definition 5.5`) and applying `Theorem 5.15` with $𝑩 = n^{-1/2}𝟏 _ n^{\prime}$ (or Bass (2024, Proposition 21.41)) gives $Z _ n \sim \mathrm{N}(0, \sigma^2)$ for every $n \ge 1$, so $G _ n(u) = G(u)$ for all $u \in ℝ$ and $Z _ n \xrightarrow{d} \mathrm{N}(0, \sigma^2)$ trivially.

**Note.** Section 8.3 Sample Mean. Source passage: Ch_08/Ch_08.md, lines 33-33; manuscript p. 166.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
