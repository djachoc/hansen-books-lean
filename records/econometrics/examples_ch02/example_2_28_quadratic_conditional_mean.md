[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.28 quadratic conditional mean)

**Depends on:** Definition 2.5, Definition (2.5 conditional expectation function)

**Statement.**
To see these points in a simple example, suppose that the true process is $Y=X+X^{2}$ with $X \sim \mathrm{\nobreakspace N}(0,1)$. In this case the true CEF is $m(x)=x+x^{2}$ and there is no error. Now consider the linear projection of $Y$ on $X$ and a constant, namely the model $Y=\beta X+\alpha+e$. Since $X \sim \mathrm{\nobreakspace N}(0,1)$ then $X$ and $X^{2}$ are uncorrelated and the linear projection takes the form $𝒫[Y \mid X]=X+1$. This is quite different from the true CEF $m(X)=$ $X+X^{2}$. The projection error equals $e=X^{2}-1$ which is a deterministic function of $X$ yet is uncorrelated with $X$. We see in this example that a projection error need not be a CEF error and a linear projection can be a poor approximation to the CEF.

**Note (addendum).** Mathematical completion: Using $𝔼[X] = 𝔼[X^{3}] = 0$, $𝔼[X^{2}] = 1$, and $𝔼[X^{4}] = 3$ for $X \sim \mathrm{N}(0, 1)$ (`hansen_2022_probabilitystatistics :: Theorem 5.4`), $\mathop{\mathrm{cov}}\nolimits(X, X^{2}) = 𝔼[X^{3}] - 𝔼[X]𝔼[X^{2}] = 0$, so `Theorem 2.10` gives $\beta = \mathop{\mathrm{cov}}\nolimits(X, X + X^{2})/\mathop{\mathrm{var}}\nolimits[X] = 1$, $\alpha = 𝔼[X + X^{2}] - 1 \cdot 0 = 1$, and mean squared approximation error $d(\beta, \alpha) = 𝔼[(X^{2} - 1)^{2}] = 𝔼[X^{4} - 2X^{2} + 1] = 2 \gt 0 = 𝔼[(Y - m(X))^{2}]$.

**Note.** Section 2.28 Limitations of the Best Linear Projection. Source passage: Ch_02/Ch_02.md, lines 1604-1604; manuscript p. 46-47.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
