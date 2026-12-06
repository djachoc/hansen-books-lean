[Econometrics: records](../README.md) / [`ch05`](README.md)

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
