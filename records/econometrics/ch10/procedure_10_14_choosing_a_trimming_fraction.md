[Econometrics: records](../README.md) / [`ch10`](README.md)

### Procedure (10.14 choosing a trimming fraction)

**Depends on:** Definition (10.14 trimmed bootstrap variance)

**Statement.**
In practice, it may be difficult to know how to select the trimming sequence $\tau _ {n}$. The rule $\tau _ {n}=O\left(e^{n / 8}\right)$ does not provide practical guidance. Instead, it may be useful to think about trimming in terms of percentages of the bootstrap draws. Thus we can set $\tau _ {n}$ so that a given small percentage $\gamma _ {n}$ is trimmed. For theoretical interpretation we would set $\gamma _ {n} \rightarrow 0$ as $n \rightarrow \infty$. In practice we might set $\gamma _ {n}=1 {\char"25}$.

**Note (addendum).** Mathematical completion: Quantile/winsorized trimming at fraction $\gamma _ n \to 0$ sets the data-dependent threshold $\widehat{\tau} _ n = Q _ {1 - \gamma _ n}^\ast(\Vert Z _ n^\ast\Vert)$; whenever $Z _ n^\ast \xrightarrow{d^\ast} Z \sim \mathrm{N}(0, 𝑽 _ \theta)$ with $𝑽 _ \theta \gt 0$ and $\gamma _ n \to 0$ slowly enough that $\gamma _ n$ exceeds the tail error $\sup _ t \vert ℙ^\ast(\Vert Z _ n^\ast\Vert \gt t) - ℙ(\Vert Z\Vert \gt t)\vert$ (e.g. $\gamma _ n \gg n^{-1/2}$ under third moments, with $\log(1/\gamma _ n) = o(n)$ so $\widehat{\tau} _ n \asymp \sqrt{2 \lambda _ {\max}(𝑽 _ \theta) \log(1/\gamma _ n)} = o(n^{1/2}){}$), Shao and Tu (1995, Section 3.2.3) show $\widehat{\tau} _ n \xrightarrow{p} \infty$ with $\widehat{\tau} _ n = O _ p(\exp(c n^{1/2}))$, whereas fixing a constant $\gamma _ n \equiv \gamma \in (0, 1)$ (such as $1{\char"25}$) yields an inconsistent but bounded-bias asymptotic limit $\mathop{\mathrm{var}}\nolimits(Z \mathbb{1}\lbrace\Vert Z\Vert \le q _ {1-\gamma}(\Vert Z\Vert)\rbrace) \lt 𝑽 _ \theta$.

**Note.** Section 10.14 Trimmed Estimator of Bootstrap Variance. Source passage: Ch_10/Ch_10.md, lines 734-734; manuscript p. 276.

**Note (references).** (1) Shao, Jun and Dongsheng Tu (1995): *The Jackknife and Bootstrap*, Springer. · [DOI 10.1007/978-1-4612-0795-5](https://doi.org/10.1007/978-1-4612-0795-5)
