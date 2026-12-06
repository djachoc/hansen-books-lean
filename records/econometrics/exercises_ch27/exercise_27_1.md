[Econometrics: records](../README.md) / [`exercises_ch27`](README.md)

### Exercise 27.1

**Depends on:** Definition (27.2 Tobit regression model), Definition (27.2 truncated distribution), Definition (27.3 inverse Mills ratio), hansen_2022_probabilitystatistics :: Theorem 5.7, hansen_2022_probabilitystatistics :: Theorem 5.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.1 Derive (27.2) and (27.3).

**Referenced equations:**

$$
    \begin{aligned}
    m^{\ast}(X) & =𝔼\left[Y^{\ast} \mid X\right]=X^{\prime} \beta, \cr
    m(X) & =𝔼[Y \mid X]=X^{\prime} \beta \Phi\left(\frac{X^{\prime} \beta}{\sigma}\right)+\sigma \phi\left(\frac{X^{\prime} \beta}{\sigma}\right)  \qquad (27.2)
    \end{aligned}
$$

$$
    \begin{aligned}
    m^{{\char"23}}(X) & =𝔼\left[Y^{{\char"23}} \mid X\right]=X^{\prime} \beta+\sigma \lambda\left(\frac{X^{\prime} \beta}{\sigma}\right) . \qquad (27.3)
    \end{aligned}
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: Use Theorems 5.7 and 5.8 of *Probability and Statistics for Economists*.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume ${\sigma \gt 0}$ in the Tobit model (27.1) so that the standardized index $X'\beta/\sigma$ is finite and the conditioning event $\lbrace Y \gt 0\rbrace = \lbrace Y^{\ast} \gt 0\rbrace$ for $Y^{{\char"23}}$ in (27.3) has strictly positive conditional probability $ℙ[Y^{\ast} \gt 0 \mid X] = \Phi(X'\beta/\sigma) \gt 0$ for every $X \in ℝ^{k}$.

**Note.** Asks for a derivation of equations (27.2) and (27.3) in Result (27.3 censored and truncated conditional means). Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 574-574; manuscript p. 867.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
