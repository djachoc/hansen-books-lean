[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.5 maximum likelihood estimator)

**Depends on:** Definition (5.5 normal regression likelihood and log-likelihood)

**Statement.**
The **maximum likelihood estimator** (**MLE**) $\left(\widehat{\beta} _ {\text {mle }}, \widehat{\sigma} _ {\text {mle }}^{2}\right)$ is the value which maximizes the log-likelihood. We can write the maximization problem as

$$
    \left(\widehat{\beta} _ {\mathrm{mle}}, \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)=\underset{\beta \in ℝ^{k}, \sigma^{2}\gt0}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}\left(\beta, \sigma^{2}\right) . \qquad (5.3)
$$

**Note (addendum).** Mathematical completion: Because the parameter space $\Theta = ℝ^{k} \times (0, \infty)$ in (5.3) is open and non-compact, existence and uniqueness of the argmax fail on two degenerate sample configurations (`hansen_2022_probabilitystatistics :: Definition 10.4`): (i) if $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$, $\ell _ {n}(\beta, \sigma^{2})$ is invariant along $\beta + \ker(𝑿)$, so $\widehat{\beta} _ {\mathrm{mle}}$ is not unique; and (ii) on the perfect-fit event $\lbrace 𝒀 \in \mathop{\mathrm{col}}\nolimits(𝑿)\rbrace$ where $\min _ {\beta \in ℝ^{k}}\sum _ {i=1}^{n}(Y _ {i} - X _ {i}'\beta)^{2} = 0$ (which occurs identically when $n \le k$ and $𝒀 \in \mathop{\mathrm{col}}\nolimits(𝑿){}$), $\lim _ {\sigma^{2} \downarrow 0}\ell _ {n}(\widehat{\beta}, \sigma^{2}) = +\infty$ so $\mathop{\mathrm{argmax}}\nolimits _ {\beta \in ℝ^{k}, \sigma^{2} \gt 0}\ell _ {n}(\beta, \sigma^{2}) = \emptyset$. Both degeneracies have probability zero when $n \gt k$, $\sigma^{2} \gt 0$, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$.

**Note.** Section 5.5 Normal Regression Model. Source passage: Ch_05/Ch_05.md, lines 216-220; manuscript p. 143.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
