[Econometrics: records](../README.md) / [`ch27`](README.md)

### Result (27.3 censored and truncated conditional means)

**Depends on:** Definition (27.2 Tobit regression model), Definition (27.2 truncated distribution), Definition (27.3 inverse Mills ratio), Exercise 27.1, hansen_2022_probabilitystatistics :: Theorem 5.8

**Regime.** Tobit censored regression model (27.1) with Y* = X'beta + e, e &#124; X ~ N(0, sigma^2), Y = max(Y*, 0), and truncated variable Y#

**Delivers.** conditional censoring probability and closed-form conditional expectation functions m*(X), m(X), and m#(X) satisfying m*(x) <= m(x) <= m#(x) with strict inequality under positive censoring probability

**Statement.**
The conditional probability of censoring is

$$
    ℙ\left[Y^{\ast}\lt0 \mid X\right]=ℙ\left[e\lt-X^{\prime} \beta \mid X\right]=\Phi\left(-\frac{X^{\prime} \beta}{\sigma}\right) .
$$

The conditional mean of the uncensored, censored, and truncated distributions are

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

Since $Y^{\ast} \leq Y \leq Y^{{\char"23}}$ it follows that

$$
    m^{\ast}(x) \leq m(x) \leq m^{{\char"23}}(x)
$$

with strict inequality if the censoring probability is positive.

**Referenced equations:**

$$
    \begin{aligned}
    & Y^{\ast}=X^{\prime} \beta+e \cr
    & \quad e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) \cr
    & Y=\max \left(Y^{\ast}, 0\right) . \qquad (27.1)
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "To obtain (27.2) and (27.3) see Theorems 5.8.4 and 5.8.6 of Probability and Statistics for Economists and Exercise 27.1."

**Note (addendum).** Mathematical completion (omitted proof of (27.2)–(27.3), strict ranking, and marginal effects): Assume ${\sigma \gt 0}$ (at $\sigma = 0$, $e = 0$ a.s. gives $ℙ[Y^{\ast} \lt 0 \mid X] = \mathbb{1}\lbrace X'\beta \lt 0\rbrace$ rather than $\Phi(-X'\beta/\sigma)$ and leaves $m^{{\char"23}}(x)$ undefined when $x'\beta \le 0$). Conditional on $X = x$, write $e = \sigma Z$ with $Z \mid X = x \sim \mathrm{N}(0, 1)$ and set $z := x'\beta/\sigma$. (1) *Censoring probability and uncensored CEF*: $ℙ[Y^{\ast} \lt 0 \mid X = x] = ℙ[Z \lt -z] = \Phi(-z) = 1 - \Phi(z) \in (0, 1)$ (which also equals $ℙ[Y = 0 \mid X = x]$ since $ℙ[Z = -z] = 0$), and $m^{\ast}(x) = x'\beta + \sigma 𝔼[Z] = x'\beta$. (2) *Truncated CEF (27.3)*: Since $ℙ[Y \gt 0 \mid X = x] = ℙ[Z \gt -z] = \Phi(z) \gt 0$ and $\phi'(u) = -u\phi(u)$ with $\lim _ {u \to \infty}\phi(u) = 0$, integrating gives $𝔼[Z\mathbb{1}\lbrace Z \gt -z\rbrace] = \int _ {-z}^{\infty}u\phi(u)\thinspace du = [-\phi(u)] _ {-z}^{\infty} = \phi(-z) = \phi(z)$ (`hansen_2022_probabilitystatistics :: Result (5.2 standard normal symmetry)`, `hansen_2022_probabilitystatistics :: Theorem 5.8`). Hence $m^{{\char"23}}(x) = 𝔼[Y^{\ast} \mid X = x, Y^{\ast} \gt 0] = \frac{𝔼[(x'\beta + \sigma Z)\mathbb{1}\lbrace Z \gt -z\rbrace]}{ℙ[Z \gt -z]} = \frac{x'\beta\Phi(z) + \sigma\phi(z)}{\Phi(z)} = x'\beta + \sigma\lambda\bigl(\frac{x'\beta}{\sigma}\bigr)$, proving (27.3). (3) *Censored CEF (27.2) and strict ranking*: Writing $Y = \max(Y^{\ast}, 0) = Y^{\ast}\mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace$ yields $m(x) = 𝔼[Y^{\ast}\mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace \mid X = x] = \Phi(z)m^{{\char"23}}(x) = x'\beta\Phi\bigl(\frac{x'\beta}{\sigma}\bigr) + \sigma\phi\bigl(\frac{x'\beta}{\sigma}\bigr)$, proving (27.2). Because $\Phi(-z) \gt 0$, $-z + \lambda(-z) \gt 0$ (`hansen_2022_probabilitystatistics :: Theorem 5.7`), and $Y^{\ast} \gt 0$ a.s. on $\lbrace Y^{\ast} \gt 0\rbrace$ implies $m^{{\char"23}}(x) \gt 0$, we obtain $m(x) - m^{\ast}(x) = \sigma\Phi(-z)[\lambda(-z) - z] \gt 0$ and $m^{{\char"23}}(x) - m(x) = (1 - \Phi(z))m^{{\char"23}}(x) = \Phi(-z)m^{{\char"23}}(x) \gt 0$, establishing $m^{\ast}(x) \lt m(x) \lt m^{{\char"23}}(x)$ for every $x \in ℝ^{k}$. (4) *Marginal effects*: Differentiating (27.2) with respect to $x$ via $\nabla _ {x}z = \beta/\sigma$, $\Phi'(z) = \phi(z)$, and $\phi'(z) = -z\phi(z)$ gives $\frac{\partial}{\partial x}𝔼[Y \mid X = x] = \Phi(z)\beta + (x'\beta)\phi(z)\frac{\beta}{\sigma} + \sigma(-z\phi(z))\frac{\beta}{\sigma} = \Phi(z)\beta + \bigl(\frac{x'\beta}{\sigma}\phi(z) - z\phi(z)\bigr)\beta = \Phi\bigl(\frac{x'\beta}{\sigma}\bigr)\beta$, where the two indirect derivative terms cancel identically (McDonald and Moffitt (1980); Amemiya (1985)), while $\frac{\partial}{\partial x}𝔼[Y^{{\char"23}} \mid X = x] = [1 + \lambda'(z)]\beta = [1 - \lambda(z)(z + \lambda(z))]\beta$, both strictly attenuating $\beta$ since $\Phi(z), 1 + \lambda'(z) \in (0, 1)$.

**Note.** The censoring probability and the inequality $m^{\ast}(x) \leq m(x) \leq m^{{\char"23}}(x)$ follow directly from $e \mid X \sim \mathrm{N}(0, \sigma^{2})$ and $Y^{\ast} \leq Y \leq Y^{{\char"23}}$. For (27.2) and (27.3), the book defers the proof to Theorems 5.8.4 and 5.8.6 (parts 4 and 6 of Theorem 5.8) of Probability and Statistics for Economists and to Exercise 27.1, which is marked UNVERIFIED (an exercise posed without a solution). Section 27.3 Censored Regression Functions. Source passage: Ch_27/Ch_27.md, lines 63-67, 71-84, 89-95; manuscript p. 855-856.

**Note (references).** (1) Amemiya, Takeshi (1985): *Advanced Econometrics*, Harvard University Press. · [ISBN 0-674-00560-0](https://openlibrary.org/books/OL3020692M/Advanced_Econometrics) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) McDonald, John F. and Robert A. Moffitt (1980): “The uses of Tobit analysis,” *Review of Economics and Statistics*, 62, 318-321. · [DOI 10.2307/1924766](https://doi.org/10.2307/1924766)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch27/NormalCensoringAndSelection.lean#L164-L252). Also: [`result_27_3_censored_truncated_conditional_means_marginal`](../../../lean/Hansen_METRICS/Ch27/NormalCensoringAndSelection.lean#L254-L288)
