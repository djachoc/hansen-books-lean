[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.5

**Depends on:** Definition 2.4, Definition A.2

**Statement.**
**Definition 2.5** For a discrete random variable $X$ with support $\left\lbrace\tau _ {j}\right\rbrace$, the **expectation** of $X$ is

$$
    𝔼[X]=\sum _ {j=1}^{\infty} \tau _ {j} \pi _ {j}
$$

if the series is convergent. (For the definition of convergence see Appendix A.1.)

**Note (addendum).** Mathematical completion: Because the support $𝒳$ is an unordered set rather than an ordered sequence, 'if the series is convergent' must mean *absolutely* convergent, $\sum _ {j=1}^{\infty}\vert\tau _ {j}\vert\pi _ {j} \lt \infty$ (with the upper limit read as $n$ when $𝒳 = \lbrace\tau _ {1}, \ldots, \tau _ {n}\rbrace$ is finite), matching Definition 2.23, `MeasureTheory.Integrable` in Mathlib, Bass (2024, Proposition 21.3), and companion `hansen_2022_econometrics :: Definition (2.2 expectation)`. If $\sum _ {j=1}^{\infty}\tau _ {j}\pi _ {j}$ converged only conditionally—for instance, if $X$ takes the distinct values $\tau _ {k} = (-1)^{k}k$ with probabilities $\pi _ {k} = 6/(\pi^{2}k^{2})$ for $k \ge 1$, where $\sum _ {k=1}^{\infty}\tau _ {k}\pi _ {k} = (6/\pi^{2})\sum _ {k=1}^{\infty}(-1)^{k}/k = -(6/\pi^{2})\log 2$ while $\sum _ {k=1}^{\infty}\vert\tau _ {k}\vert\pi _ {k} = \infty$—then by Riemann's rearrangement theorem permuting the enumeration of $𝒳$ would make $\sum _ {j=1}^{\infty}\tau _ {\sigma(j)}\pi _ {\sigma(j)}$ converge to any prescribed real number or diverge, so $𝔼[X]$ would not be a well-defined property of the distribution.

**Note.** The pointer is to the definition of sequence convergence in Appendix A.1, applied here to the partial sums. Appendix A.2 gives the explicit series definition. Section 2.5 Expectation. Source passage: Ch_02/Ch_02.md, lines 98-104; manuscript p. 25.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
