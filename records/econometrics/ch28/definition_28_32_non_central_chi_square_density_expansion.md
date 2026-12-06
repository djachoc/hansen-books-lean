[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.32 non-central chi-square density expansion)

**Depends on:** none

**Statement.**
Before providing the proof of Theorem 28.10 we present two technical results related to the noncentral chi-square density function with degree of freedom $K$ and non-centrality parameter $\lambda$ which equals

$$
    f _ {K}(x, \lambda)=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {K+2 i}(x) \qquad (28.37)
$$

where $f _ {r}(x)=\frac{x^{r / 2-1} e^{-x / 2}}{\left.2^{r / 2} \Gamma(r / 2)\right)}$ is the $\chi _ {K}^{2}$ density function.

**Note (printed slip).** In the inline formula for $f _ r(x)$, the denominator prints $2^{r/2}\Gamma(r/2))$ with an extra closing parenthesis, and the prose calls $f _ r(x)$ the $\chi _ K^2$ density function instead of the $\chi _ r^2$ density function.

**Note (addendum).** Mathematical completion: Complementing the printed-slip note on $f _ {r}(x) = \frac{x^{r/2 - 1}e^{-x/2}}{2^{r/2}\Gamma(r/2)}$ ($x \gt 0$, $r \gt 0$), well-posedness of (28.37) requires $x \gt 0$, $K \gt 0$, and ${\lambda \ge 0}$, using the convention $0^{0} := 1$ at $\lambda = 0$ so only the $i = 0$ term survives ($f _ {K}(x, 0) = f _ {K}(x){}$). Since every summand is nonnegative on $(0, \infty)$ and $\int _ {0}^{\infty}f _ {K+2i}(x)\thinspace dx = 1$, Tonelli's theorem gives $\int _ {0}^{\infty}f _ {K}(x, \lambda)\thinspace dx = \sum _ {i=0}^{\infty}\frac{e^{-\lambda/2}(\lambda/2)^{i}}{i!} = 1$, expressing $\chi _ {K}^{2}(\lambda)$ as a $\mathop{\mathrm{Poisson}}\nolimits(\lambda/2)$ mixture of central $\chi _ {K+2i}^{2}$ distributions (`hansen_2022_probabilitystatistics :: Definition (3.19 non-central chi-square distribution)`).

**Note.** Poisson-mixture series representation (28.37) of the non-central chi-square density $f _ K(x,\lambda)$ with $K$ degrees of freedom and non-centrality parameter $\lambda$. Section 28.32 Technical Proofs. Source passage: Ch_28/Ch_28.md, lines 1832-1838; manuscript p. 918.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
