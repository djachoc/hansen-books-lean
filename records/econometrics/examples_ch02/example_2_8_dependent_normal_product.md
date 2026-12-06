[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.8 dependent normal product)

**Depends on:** Definition (2.8 mean independence)

**Statement.**
As a simple example of a case where $X$ and $e$ are mean independent yet dependent let $e=X u$ where $X$ and $u$ are independent $\mathrm{N}(0,1)$. Then conditional on $X$ the error $e$ has the distribution $\mathrm{N}\left(0, X^{2}\right)$. Thus $𝔼[e \mid X]=0$ and $e$ is mean independent of $X$, yet $e$ is not fully independent of $X$. Mean independence does not imply full independence.

**Note (addendum).** Mathematical completion: Rigorous verification of all three properties for independent $X, u \sim \mathrm{N}(0, 1)$ and $e = X u$: (1) conditional on $X = x$, $xu \sim \mathrm{N}(0, x^{2})$ for $x \ne 0$ (`hansen_2022_probabilitystatistics :: Theorem 5.1`) and equals the degenerate point mass $\delta _ {0} = \mathrm{N}(0, 0)$ at $x = 0$; (2) by `hansen_2022_probabilitystatistics :: Theorem 4.5`, $𝔼\vert e\vert = 𝔼\vert X\vert\thinspace 𝔼\vert u\vert = 2/\pi \lt \infty$, so `Theorem 2.3` and `Davidson (1994, Corollary 10.23)` give $𝔼[e \mid X] = X𝔼[u \mid X] = X𝔼[u] = 0$ $ℙ$-a.s.; and (3) $e$ and $X$ fail statistical independence because $\mathop{\mathrm{cov}}\nolimits(X^{2}, e^{2}) = 𝔼[X^{4}u^{2}] - 𝔼[X^{2}]𝔼[X^{2}u^{2}] = 3 \cdot 1 - 1 \cdot 1 = 2 \ne 0$ (`hansen_2022_probabilitystatistics :: Theorem 5.4`), contradicting `hansen_2022_probabilitystatistics :: Theorem 4.7` and `hansen_2022_probabilitystatistics :: Theorem 4.8`.

**Note.** Section 2.8 CEF Error. Source passage: Ch_02/Ch_02.md, lines 449-449; manuscript p. 23-24.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
