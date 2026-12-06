[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.14 likelihood scores)

**Depends on:** Definition (5.5 normal regression likelihood and log-likelihood)

**Statement.**
The likelihood scores for the normal regression model are

$$
    \frac{\partial}{\partial \beta} \ell _ {n}\left(\beta, \sigma^{2}\right)=\frac{1}{\sigma^{2}} \sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)=\frac{1}{\sigma^{2}} \sum _ {i=1}^{n} X _ {i} e _ {i}
$$

and

$$
    \frac{\partial}{\partial \sigma^{2}} \ell _ {n}\left(\beta, \sigma^{2}\right)=-\frac{n}{2 \sigma^{2}}+\frac{1}{2 \sigma^{4}} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}=\frac{1}{2 \sigma^{4}} \sum _ {i=1}^{n}\left(e _ {i}^{2}-\sigma^{2}\right) .
$$

**Note (addendum).** Mathematical completion: Requires $(\beta, \sigma^{2})$ in the open parameter space $\Theta = ℝ^{k} \times (0, \infty)$ ($n \ge 1$). Differentiating $\ell _ {n}(\beta, \sigma^{2})$ in (5.2) via $\frac{\partial}{\partial\beta}(Y _ {i} - X _ {i}'\beta)^{2} = -2X _ {i}(Y _ {i} - X _ {i}'\beta)$ and scalar derivatives $\frac{\partial}{\partial(\sigma^{2})}\log(2\pi\sigma^{2}) = \sigma^{-2}$, $\frac{\partial}{\partial(\sigma^{2})}(\sigma^{-2}) = -\sigma^{-4}$ yields the $(k + 1) \times 1$ score vector $S _ {n}(\beta, \sigma^{2}) = \bigl(\sigma^{-2}𝒆'𝑿,\thinspace (2\sigma^{4})^{-1}\sum _ {i=1}^{n}(e _ {i}^{2} - \sigma^{2})\bigr)'$. Under $𝒆 \mid 𝑿 \sim \mathrm{N}(𝟎, \sigma^{2}𝑰 _ {n})$, $𝔼[𝒆 \mid 𝑿] = 𝟎$ and $𝔼[e _ {i}^{2} \mid 𝑿] = \sigma^{2}$ immediately verify $𝔼[S _ {n}(\beta, \sigma^{2}) \mid 𝑿] = 𝟎$ (`hansen_2022_probabilitystatistics :: Theorem 10.4`).

**Note.** Section 5.14 Information Bound for Normal Regression. Source passage: Ch_05/Ch_05.md, lines 667-677; manuscript p. 153.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
