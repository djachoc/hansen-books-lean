[Econometrics: records](../README.md) / [`ch27`](../ch27.md) / part 1 of 2

### Definition (27.2 Tobit regression model)

**Depends on:** none

**Statement.**
To answer these questions it is useful to have a statistical model. A classical framework is **censored regression**, which posits that the observed variable is a censored version of a latent continuously-distributed variable. Without loss of generality we focus on the case of **censoring from below** at zero.

The censored regression model was proposed by Tobin (1958) to explain household consumption of durable goods. Tobin observed that in survey data, durable good consumption is zero for a positive fraction of households. He proposed treating the observations as censored realizations from a continuous distribution. His model is

$$
    \begin{aligned}
    & Y^{\ast}=X^{\prime} \beta+e \cr
    & \quad e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) \cr
    & Y=\max \left(Y^{\ast}, 0\right) . \qquad (27.1)
    \end{aligned}
$$

This model is known as **Tobit regression** or **censored regression**. It is also known as the **Type 1 Tobit model**. The variable $Y^{\ast}$ is latent (unobserved). The observed variable $Y$ is censored from below at zero. This means that positive values are uncensored and negative values are transformed to 0 . This censoring model replicates the observed phenomenon of a pile-up of observations at 0.

**Note (addendum).** Mathematical completion: Well-posedness of (27.1) on $(\Omega, ℱ, ℙ)$ requires $X \in ℝ^{k}$, $\beta \in ℝ^{k}$, and strictly positive error scale ${\sigma \gt 0}$ (at $\sigma = 0$, $e = 0$ a.s. eliminates the continuous component and causes division by zero whenever expressions standardize by $\sigma$). Because $\sigma^{2}$ does not depend on $X$, the conditional normality specification $e \mid X \sim \mathrm{N}(0, \sigma^{2})$ has nonrandom conditional characteristic function $𝔼[\exp(ite) \mid X] = \exp(-\sigma^{2}t^{2}/2)$, which by the law of iterated expectations is equivalent to $e \sim \mathrm{N}(0, \sigma^{2})$ being statistically independent of $X$ ($e \perp X$). Since $y \mapsto \max(y, 0)$ is ${1}$-Lipschitz and hence Borel measurable, $Y = \max(X'\beta + e, 0)$ is a nonnegative random variable whose regular conditional law $P _ {Y \mid X = x}$ on $([0, \infty), ℬ([0, \infty)))$ has Lebesgue decomposition $\Phi(-x'\beta/\sigma)\delta _ {0} + [\sigma^{-1}\phi((y - x'\beta)/\sigma)\mathbb{1} _ {(0, \infty)}(y)]\thinspace dy$ (`hansen_2022_probabilitystatistics :: Result (2.22 distribution and mean under censoring)`). Censoring at an arbitrary known threshold $c \in ℝ$ from below ($Y = \max(Y^{\ast}, c){}$) or from above ($Y = \min(Y^{\ast}, c){}$) reduces algebraically to (27.1) via $Y - c = \max(Y^{\ast} - c, 0)$ or $c - Y = \max(c - Y^{\ast}, 0)$.

**Note.** Introduces censored regression (Tobit regression or Type 1 Tobit model) with censoring from below at zero. Section 27.2 Censoring. Source passage: Ch_27/Ch_27.md, lines 17-29; manuscript p. 853-854.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Tobin, James (1958): “Estimation of relationships for limited dependent variables,” *Econometrica, 2*6, 24-36. · [DOI 10.2307/1907382](https://doi.org/10.2307/1907382)

---

### Definition (27.2 truncated distribution)

**Depends on:** Definition (27.2 Tobit regression model)

**Statement.**
A common "remedy" to the censoring problem is deletion of the censored observations. This creates a **truncated** distribution which is defined by the following transformation

$$
    Y^{{\char"23}}=\left\lbrace\begin{array}{cc}
    Y & \text { if } Y\gt0 \cr
    \text { missing } & \text { if } Y=0 .
    \end{array}\right.
$$

To summarize: we distinguish between three distributions and variables: **uncensored** $\left(Y^{\ast}\right)$, **censored** $(Y)$, and **truncated** $\left(Y^{{\char"23}}\right)$.

**Note (addendum).** Mathematical completion: Because $\text{missing}$ is not an element of $ℝ$, on $(\Omega, ℱ, ℙ)$ the truncated outcome $Y^{{\char"23}}$ is formalized in Lean 4 / `Mathlib` either as an $\mathrm{Option}\thinspace ℝ$-valued map ($\mathrm{some}(Y(\omega))$ on $\lbrace Y \gt 0\rbrace$ and $\mathrm{none}$ on $\lbrace Y = 0\rbrace$) or as the restriction of $Y$ (equivalently $Y^{\ast}$) to the conditional probability space $(\Omega, ℱ, ℙ(\cdot \mid Y \gt 0))$, which requires $ℙ[Y \gt 0] = ℙ[Y^{\ast} \gt 0] \gt 0$ (and conditionally on $X = x$, $ℙ[Y \gt 0 \mid X = x] = \Phi(x'\beta/\sigma) \gt 0$, guaranteed for every $x \in ℝ^{k}$ when ${\sigma \gt 0}$). Accordingly, while $Y^{\ast} \le \max(Y^{\ast}, 0) = Y$ holds pointwise on $\Omega$, the ordering $Y \le Y^{{\char"23}}$ invoked in Section 27.3 is first-order stochastic dominance between conditional laws rather than a pointwise inequality on $\lbrace Y = 0\rbrace$: for any $x \in ℝ^{k}$ with $p _ {0}(x) := ℙ[Y = 0 \mid X = x] \lt 1$ and every $t \ge 0$, $F _ {Y^{{\char"23}} \mid X}(t \mid x) = \frac{F _ {Y \mid X}(t \mid x) - p _ {0}(x)}{1 - p _ {0}(x)} \le F _ {Y \mid X}(t \mid x)$ since $F _ {Y \mid X}(t \mid x) \le 1$ and $p _ {0}(x) \ge 0$, with strict inequality on $\lbrace t \ge 0 : F _ {Y \mid X}(t \mid x) \lt 1\rbrace$ whenever $p _ {0}(x) \gt 0$.

**Note.** Section 27.2 Censoring. Source passage: Ch_27/Ch_27.md, lines 39-46, 56-56; manuscript p. 854-855.

---

### Definition (27.3 inverse Mills ratio)

**Depends on:** none

**Statement.**
The function $\lambda(x)=\phi(x) / \Phi(x)$ in (27.3) is called the **inverse Mills ratio**.

**Referenced equations:**

$$
    \begin{aligned}
    m^{{\char"23}}(X) & =𝔼\left[Y^{{\char"23}} \mid X\right]=X^{\prime} \beta+\sigma \lambda\left(\frac{X^{\prime} \beta}{\sigma}\right) . \qquad (27.3)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Since $\phi(x) = (2\pi)^{-1/2}\exp(-x^{2}/2) \gt 0$ and $\Phi(x) = \int _ {-\infty}^{x}\phi(u)\thinspace du \in (0, 1)$ for all $x \in ℝ$ (`hansen_2022_probabilitystatistics :: Definition (5.2 standard normal distribution function)`), the inverse Mills ratio $\lambda = \phi/\Phi : ℝ \to (0, \infty)$ is everywhere strictly positive and $C^{\infty}$ (`hansen_2022_probabilitystatistics :: Definition 5.3`). Using $\Phi'(x) = \phi(x)$ and $\phi'(x) = -x\phi(x)$, the quotient rule gives $\lambda'(x) = \frac{-x\phi(x)\Phi(x) - \phi(x)^{2}}{\Phi(x)^{2}} = -\lambda(x)(x + \lambda(x))$, i.e., $\lambda'(x) + \lambda(x)^{2} = -x\lambda(x)$. To establish the sharp derivative bounds (`hansen_2022_probabilitystatistics :: Theorem 5.7`), let $U _ {x}$ have the lower-truncated standard normal density $p _ {x}(u) = \frac{\phi(u)}{\Phi(x)}\mathbb{1}\lbrace u \gt -x\rbrace$ (using $1 - \Phi(-x) = \Phi(x)$ from `hansen_2022_probabilitystatistics :: Result (5.2 standard normal symmetry)`); integrating $\phi'(u) = -u\phi(u)$ and $(-u\phi(u))' = (u^{2} - 1)\phi(u)$ on $(-x, \infty)$ yields $𝔼[U _ {x}] = \frac{\phi(-x)}{\Phi(x)} = \lambda(x)$ and $𝔼[U _ {x}^{2}] = \frac{\Phi(x) - x\phi(x)}{\Phi(x)} = 1 - x\lambda(x)$, so $\mathop{\mathrm{var}}\nolimits[U _ {x}] = 1 - x\lambda(x) - \lambda(x)^{2} = 1 + \lambda'(x)$. Because $U _ {x} \gt -x$ a.s. and $p _ {x}$ is nondegenerate, $\lambda(x) = 𝔼[U _ {x}] \gt -x$ (so $x + \lambda(x) \gt 0$ and $\lambda'(x) \lt 0$) and $\mathop{\mathrm{var}}\nolimits[U _ {x}] \gt 0$, proving $0 \lt \lambda(x)(x + \lambda(x)) \lt 1$ and $-1 \lt \lambda'(x) \lt 0$ for all $x \in ℝ$ (under the upper-tail convention $\tilde{\lambda}(c) := \phi(c)/(1 - \Phi(c)) = \lambda(-c)$, this reads $\tilde{\lambda}'(c) = \tilde{\lambda}(c)(\tilde{\lambda}(c) - c)$ with $0 \lt \tilde{\lambda}(c)(\tilde{\lambda}(c) - c) \lt 1$). Furthermore, $\lim _ {x \to +\infty}\lambda(x) = 0$, $\lambda(x) = -x - x^{-1} + O(\vert x\vert^{-3}) \to +\infty$ as $x \to -\infty$, and $\lambda''(x) \gt 0$ on $ℝ$ (Sampford (1953)), making $\lambda : ℝ \to (0, \infty)$ a strictly decreasing, strictly convex $C^{\infty}$ diffeomorphism.

**Note.** Here $\phi(x)$ and $\Phi(x)$ denote the standard normal density and distribution functions. Section 27.3 Censored Regression Functions. Source passage: Ch_27/Ch_27.md, lines 86-86; manuscript p. 856.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Sampford, M. R. (1953): “Some inequalities on Mill’s ratio and related functions,” *The Annals of Mathematical Statistics*, 24, 130-132. · [DOI 10.1214/aoms/1177729093](https://doi.org/10.1214/aoms/1177729093)

---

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

---

### Result (27.4 Greene BLP attenuation under normal regressors)

**Depends on:** Definition (27.2 Tobit regression model), Definition (27.3 inverse Mills ratio), hansen_2022_probabilitystatistics :: Theorem 5.8

**Regime.** censored normal regression Y* = alpha + X'beta + e with e &#124; X ~ N(0, sigma^2), Y = max(Y*, 0), and normal regressors X ~ N(0, Sigma) with invertible Sigma

**Delivers.** algebraic identity beta_BLP = beta (1 - pi) relating the best linear predictor slope to the latent slope and censoring probability pi = P[Y = 0]

**Statement.**
Write the model with an explicit intercept as $Y^{\ast}=\alpha+X^{\prime} \beta+e$ and assume $X \sim \mathrm{\nobreakspace N}(0, \Sigma)$. Greene showed that the best linear predictor slope coefficient is

$$
    \beta _ {\mathrm{BLP}}=\beta(1-\pi) \qquad (27.4)
$$

where $\pi=ℙ[Y=0]$ is the censoring probability.

**Referenced equations:**

$$
    \begin{aligned}
    & Y^{\ast}=X^{\prime} \beta+e \cr
    & \quad e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) \cr
    & Y=\max \left(Y^{\ast}, 0\right) . \qquad (27.1)
    \end{aligned}
$$

**Proof.**
We close this section by deriving (27.4). The calculation is simplified by a trick suggested by Goldberger (1981). Notice that $Y^{\ast} \sim \mathrm{\nobreakspace N}\left(\alpha, \sigma _ {Y}^{2}\right)$ with $\sigma _ {Y}^{2}=\sigma^{2}+\beta^{\prime} \Sigma \beta$. Using the moments of the truncated normal distribution (*Probability and Statistics for Economists*, Theorems 5.7.6 and 5.7.8) and setting $\lambda=\lambda\left(\alpha / \sigma _ {Y}\right)$ we can calculate that

$$
    \begin{aligned}
    𝔼\left[\left(Y^{\ast}-\alpha\right) Y^{\ast} \mid Y^{\ast}\gt0\right] & =\mathop{\mathrm{var}}\nolimits\left[Y^{\ast} \mid Y^{\ast}\gt0\right]+\left(𝔼\left[Y^{\ast} \mid Y^{\ast}\gt0\right]-\alpha\right) 𝔼\left[Y^{\ast} \mid Y^{\ast}\gt0\right] \cr
    & =\sigma _ {Y}^{2}\left(1-\frac{\alpha}{\sigma _ {Y}} \lambda-\lambda^{2}\right)+\sigma _ {Y} \lambda\left(\alpha+\sigma _ {Y} \lambda\right)=\sigma _ {Y}^{2} .
    \end{aligned}
$$

The projection of $X$ on $Y^{\ast}$ is $X=𝔼\left[X Y^{\ast}\right] \sigma _ {Y}^{-2}\left(Y^{\ast}-\alpha\right)+u$ where $u$ is independent of $Y^{\ast}$. This implies

$$
    \begin{aligned}
    𝔼\left[X Y^{\ast} \mid Y^{\ast}\gt0\right] & =𝔼\left[\left(𝔼\left[X Y^{\ast}\right] \sigma _ {Y}^{-2}\left(Y^{\ast}-\alpha\right)+u\right) Y^{\ast} \mid Y^{\ast}\gt0\right] \cr
    & =𝔼\left[X Y^{\ast}\right] \sigma _ {Y}^{-2} 𝔼\left[\left(Y^{\ast}-\alpha\right) Y^{\ast} \mid Y^{\ast}\gt0\right] \cr
    & =𝔼\left[X Y^{\ast}\right] .
    \end{aligned}
$$

Hence

$$
    \begin{aligned}
    \beta _ {\mathrm{BLP}} & =𝔼\left[X X^{\prime}\right]^{-1} 𝔼[X Y] \cr
    & =𝔼\left[X X^{\prime}\right]^{-1} 𝔼\left[X Y^{\ast} \mid Y^{\ast}\gt0\right] (1-\pi) \cr
    & =𝔼\left[X X^{\prime}\right]^{-1} 𝔼\left[X Y^{\ast}\right] (1-\pi) \cr
    & =\beta(1-\pi)
    \end{aligned}
$$

which is (27.4) as claimed.

**Note (printed slip).** The derivation cites 'Probability and Statistics for Economists, Theorems 5.7.6 and 5.7.8' for the moments of the truncated normal distribution; read 'Theorems 5.8.6 and 5.8.8' (parts 6 and 8 of Theorem 5.8, as Theorem 5.7 gives properties of the inverse Mills ratio).

**Note (addendum).** Mathematical completion: Implicitly requires symmetric positive-definite regressor covariance ${\Sigma \gt 0}$ (so $𝔼[XX'] = \Sigma$ is invertible), $e \mid X \sim \mathrm{N}(0, \sigma^{2})$ ($e \perp X$), and $\sigma _ {Y}^{2} = \sigma^{2} + \beta'\Sigma\beta \gt 0$ (guaranteed whenever ${\sigma \gt 0}$, while if $\sigma = 0$ and $\beta = 0$ then $Y = \max(\alpha, 0)$ is constant and $\beta _ {\mathrm{BLP}} = 0 = \beta(1 - \pi)$ trivially); if $X \sim \mathrm{N}(\mu _ {X}, \Sigma)$ has nonzero mean $\mu _ {X} \in ℝ^{k}$, centering $\widetilde{X} := X - \mu _ {X} \sim \mathrm{N}(0, \Sigma)$ and $\widetilde{\alpha} := \alpha + \mu _ {X}'\beta$ yields the same slope $\beta _ {\mathrm{BLP}} = \Sigma^{-1}\mathop{\mathrm{cov}}\nolimits(X, Y) = \beta(1 - \pi)$. In Goldberger's (1981) proof, independence $X \perp e$ and `hansen_2022_probabilitystatistics :: Theorem 5.15` imply that $(X', Y^{\ast})'$ is jointly normal with $\mathop{\mathrm{cov}}\nolimits(X, Y^{\ast}) = 𝔼[XY^{\ast}] = \Sigma\beta$; hence by `hansen_2022_probabilitystatistics :: Theorem 5.16` and `hansen_2022_probabilitystatistics :: Theorem 5.13`, the reverse-projection error $u := X - 𝔼[XY^{\ast}]\sigma _ {Y}^{-2}(Y^{\ast} - \alpha)$ has $𝔼[u] = 0$, $\mathop{\mathrm{cov}}\nolimits(u, Y^{\ast}) = 0$, and full independence $u \perp Y^{\ast}$ (mere uncorrelatedness would not suffice), so Fubini's theorem gives $𝔼[uY^{\ast}\mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace] = 𝔼[u]\thinspace 𝔼[Y^{\ast}\mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace] = 0$ and thus $𝔼[uY^{\ast} \mid Y^{\ast} \gt 0] = 0$; finally $Y = Y^{\ast}\mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace$ and $ℙ[Y^{\ast} = 0] = 0$ yield $𝔼[XY] = 𝔼[XY^{\ast} \mid Y^{\ast} \gt 0] (1 - \pi) = \Sigma\beta(1 - \pi)$ (equivalently, Stein's Lemma in `hansen_2022_probabilitystatistics :: Theorem 15.4` applied to $g(y) = \max(y, 0)$ with weak derivative $\mathbb{1}\lbrace y \gt 0\rbrace$ gives $\mathop{\mathrm{cov}}\nolimits(X, \max(Y^{\ast}, 0)) = \mathop{\mathrm{cov}}\nolimits(X, Y^{\ast})ℙ[Y^{\ast} \gt 0]$; Greene (1981)). Without joint normality of $X$, proportionality (27.4) fails and censoring can even induce nonzero BLP coefficients on irrelevant regressors: for $X _ {1} \sim \mathrm{N}(0, 1)$, $X _ {2} = (X _ {1}^{2} - 1)/\sqrt{2}$ ($𝔼[X] = 0$, $\mathop{\mathrm{var}}\nolimits(X) = 𝑰 _ {2}$), $\alpha = 0$, $\sigma = 1$, and $\beta = (1, 0)'$, Greene's formula gives $\beta _ {2}(1 - \pi) = 0$ whereas integration by parts yields $\beta _ {\mathrm{BLP}, 2} = 𝔼[X _ {2}(X _ {1}\Phi(X _ {1}) + \phi(X _ {1}))] = (2\sqrt{2\pi})^{-1} \gt 0$. On the truncated subsample $\lbrace Y \gt 0\rbrace$ under $X \sim \mathrm{N}(0, \Sigma)$, $u \perp Y^{\ast}$ similarly gives $\mathop{\mathrm{cov}}\nolimits(X, Y^{\ast} \mid Y^{\ast} \gt 0) = (1 - \delta)\Sigma\beta$ and $\mathop{\mathrm{var}}\nolimits(X \mid Y^{\ast} \gt 0) = \Sigma - \delta\sigma _ {Y}^{-2}\Sigma\beta\beta'\Sigma$ with $\delta := -\lambda'(\alpha/\sigma _ {Y}) \in (0, 1)$, whence Sherman–Morrison inversion yields $\beta _ {\mathrm{trunc}} = \frac{1 - \delta}{1 - \delta R^{2}}\beta$ ($R^{2} := \beta'\Sigma\beta/\sigma _ {Y}^{2} \in [0, 1){}$), which is strictly attenuated whenever ${\sigma \gt 0}$ (Goldberger (1981)).

**Note.** The derivation is given in the closing paragraph of Section 27.4 via Goldberger's (1981) reverse-projection argument. Section 27.4 The Bias of Least Squares Estimation. Source passage: Ch_27/Ch_27.md, lines 105-111; proof lines 116-146; manuscript p. 856.

**Note (references).** (1) Goldberger, Arthur S. (1981): “Linear regression after selection,” *Journal of Econometrics*, 15, 357-366. · [DOI 10.1016/0304-4076(81)90100-7](https://doi.org/10.1016/0304-4076%2881%2990100-7) (2) Greene, William H. (1981): “On the asymptotic bias of the ordinary least squares estimator of the Tobit model,” *Econometrica*, 49, 505-513. · [DOI 10.2307/1913323](https://doi.org/10.2307/1913323) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch27/NormalCensoringAndSelection.lean#L700-L813)

---

### Definition (27.5 Tobit maximum likelihood estimator)

**Depends on:** Definition (27.2 Tobit regression model)

**Statement.**
The censored variable $Y$ has a conditional distribution function which is a mixture of continuous and discrete components:

$$
    F(y \mid x)=\left\lbrace\begin{array}{cc}
    0, & y\lt0 \cr
    \Phi\left(\frac{y-x^{\prime} \beta}{\sigma}\right), & y \geq 0 .
    \end{array}\right.
$$

The associated density ${ }^{3}$ function is

$$
    f(y \mid x)=\Phi\left(-\frac{x^{\prime} \beta}{\sigma}\right)^{\mathbb{1}\lbrace y=0\rbrace}\left[\sigma^{-1} \phi\left(\frac{y-x^{\prime} \beta}{\sigma}\right)\right]^{\mathbb{1}\lbrace y\gt0\rbrace} .
$$

The first component is the probability of censoring and the second component is the normal regression density.

The log-likelihood is the sum of the log density functions evaluated at the observations:

$$
    \begin{aligned}
    \ell _ {n}\left(\beta, \sigma^{2}\right) & =\sum _ {i=1}^{n} \log f\left(Y _ {i} \mid X _ {i}\right) \cr
    & =\sum _ {i=1}^{n}\left(\mathbb{1}\left\lbrace Y _ {i}=0\right\rbrace \log f\left(Y _ {i} \mid X _ {i}\right)+\mathbb{1}\left\lbrace Y _ {i}\gt0\right\rbrace \log \left[\sigma^{-1} \phi\left(\frac{Y _ {i}-X _ {i}^{\prime} \beta}{\sigma}\right)\right]\right) \cr
    & =\sum _ {Y _ {i}=0} \log \Phi\left(-\frac{X _ {i}^{\prime} \beta}{\sigma}\right)-\frac{1}{2} \sum _ {Y _ {i}\gt0}\left(\log \left(2 \pi \sigma^{2}\right)+\frac{1}{\sigma^{2}}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}\right) .
    \end{aligned}
$$

The first component is the same as in a probit model, and the second component is the same as for the normal regression model.

The MLE $\left(\widehat{\beta}, \widehat{\sigma}^{2}\right)$ are the values which maximize the log-likelihood $\ell _ {n}\left(\beta, \sigma^{2}\right)$. This estimator was nicknamed "Tobit" by Goldberger because of its connection with the probit estimator.

**Referenced equations:**

$$
    \begin{aligned}
    & Y^{\ast}=X^{\prime} \beta+e \cr
    & \quad e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) \cr
    & Y=\max \left(Y^{\ast}, 0\right) . \qquad (27.1)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Formally, on $([0, \infty), ℬ([0, \infty)))$ equipped with the $\sigma$-finite dominating measure $\mu := \delta _ {0} + \lambda\vert _ {(0, \infty)}$ (Dirac point mass at ${0}$ plus Lebesgue measure on $(0, \infty)$, taking $0^{0} := 1$), $f(y \mid x)$ is the exact Radon–Nikodym density $\frac{dP _ {Y \mid X = x}}{d\mu}(y)$ for $(\beta, \sigma^{2}) \in ℝ^{k} \times (0, \infty)$, integrating to $\Phi(-x'\beta/\sigma) + \int _ {0}^{\infty}\sigma^{-1}\phi((y - x'\beta)/\sigma)\thinspace dy = 1$ (in the second line of the $\ell _ {n}$ display, $\mathbb{1}\lbrace Y _ {i} = 0\rbrace\log f(Y _ {i} \mid X _ {i}) = \mathbb{1}\lbrace Y _ {i} = 0\rbrace\log\Phi(-X _ {i}'\beta/\sigma){}$). Existence of a finite maximizer $(\widehat{\beta}, \widehat{\sigma}^{2}) \in ℝ^{k} \times (0, \infty)$ requires $n _ {1} := \sum _ {i=1}^{n}\mathbb{1}\lbrace Y _ {i} \gt 0\rbrace \ge 1$ and rules out zero-residual fit on uncensored data ($Y _ {i} = X _ {i}'\beta$ for $Y _ {i} \gt 0$ with $X _ {i}'\beta \le 0$ for $Y _ {i} = 0$, along which $\sigma^{2} \downarrow 0$ drives $\ell _ {n} \to +\infty$) and probit separation (Olsen (1978); Pratt (1981)). Under i.i.d. sampling from (27.1) with $\sigma _ {0}^{2} \gt 0$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝔼[XX'] \gt 0$, $(\widehat{\beta}, \widehat{\sigma}^{2})$ is consistent and $\sqrt{n}$-asymptotically normal (Amemiya (1973); consistency from Newey and McFadden (1994, Theorem 2.7) applied to Olsen's concave reparameterization in `Result (27.5 Olsen global concavity of reparameterized Tobit log-likelihood)` and mapped back by continuity, since the Tobit parameter space is not compact; asymptotic normality from Newey and McFadden (1994, Theorem 3.3), with that consistency in place of its compact-parameter-space hypotheses). Crucially, unlike uncensored Gaussian QMLE (OLS), the Tobit $\beta$-score $s _ {\beta}(Y, X; \beta, \sigma^{2}) = -\sigma^{-1}\mathbb{1}\lbrace Y = 0\rbrace\lambda(-X'\beta/\sigma)X + \sigma^{-2}\mathbb{1}\lbrace Y \gt 0\rbrace(Y - X'\beta)X$ fails to have mean zero at $\beta _ {0}$ under either conditional heteroskedasticity or non-normality: if $e \mid X \sim \mathrm{N}(0, \sigma^{2}(X))$ with nonconstant $\sigma^{2}(X)$, then $𝔼[s _ {\beta}(Y, X; \beta _ {0}, \sigma^{2}) \mid X] = \sigma^{-1}X\bigl\lbrace-\Phi(-X'\beta _ {0}/\sigma(X))\lambda(-X'\beta _ {0}/\sigma) + \frac{\sigma(X)}{\sigma}\phi(X'\beta _ {0}/\sigma(X))\bigr\rbrace \ne 0$ for every constant ${\sigma \gt 0}$ (Hurd (1979); Arabmazar and Schmidt (1981)), and if $e \perp X$ is homoskedastic ($𝔼[e] = 0$, $\mathop{\mathrm{var}}\nolimits(e) = \sigma _ {0}^{2}$) with non-normal CDF $F _ {e}$, then $𝔼[s _ {\beta}(Y, X; \beta _ {0}, \sigma _ {0}^{2}) \mid X] = \sigma _ {0}^{-1}X\bigl\lbrace-F _ {e}(-X'\beta _ {0})\lambda(-X'\beta _ {0}/\sigma _ {0}) + \sigma _ {0}^{-1}𝔼[e\mathbb{1}\lbrace e \gt -X'\beta _ {0}\rbrace]\bigr\rbrace \ne 0$ in general (Arabmazar and Schmidt (1982); Goldberger (1983)), making Tobit MLE inconsistent.

**Note.** Footnote 3 notes that since the distribution function is discontinuous at $y = 0$, the density is technically the derivative with respect to a mixed continuous/discrete measure. Amemiya (1973) established the asymptotic normality of the Tobit MLE. Section 27.5 Tobit Estimator. Source passage: Ch_27/Ch_27.md, lines 152-181; manuscript p. 857-858.

**Note (references).** (1) Amemiya, Takeshi (1973): “Regression analysis when the dependent variable is truncated normal,” *Econometrica*, 41, 997-1016. · [DOI 10.2307/1914031](https://doi.org/10.2307/1914031) (2) Arabmazar, Abbas and Peter Schmidt (1981): “Further evidence on the robustness of the Tobit estimator to heteroskedasticity,” *Journal of Econometrics*, 17, 253-258. · [DOI 10.1016/0304-4076(81)90029-4](https://doi.org/10.1016/0304-4076%2881%2990029-4) (3) Arabmazar, Abbas and Peter Schmidt (1982): “An investigation of the robustness of the Tobit estimator to non-normality,” *Econometrica*, 50, 1055-1063. · [DOI 10.2307/1912776](https://doi.org/10.2307/1912776) (4) Goldberger, Arthur S. (1983): “Abnormal selection bias,” in Samuel Karlin, Takeshi Amemiya, and Leo A. Goodman (editors) *Studies in Econometrics, Time Series, and Multivariate Statistics*, 67-84, Academic Press. · [DOI 10.1016/b978-0-12-398750-1.50009-7](https://doi.org/10.1016/b978-0-12-398750-1.50009-7) (5) Hurd, Michael (1979): “Estimation in truncated samples when there is heteroscedasticity,” *Journal of Econometrics*, 11, 247-258. · [DOI 10.1016/0304-4076(79)90039-3](https://doi.org/10.1016/0304-4076%2879%2990039-3) (6) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (7) Olsen, Randall J. (1978): “Note on the uniqueness of the maximum likelihood estimator for the Tobit model,” *Econometrica*, 46, 1211-1215. · [DOI 10.2307/1911445](https://doi.org/10.2307/1911445) (8) Pratt, John W. (1981): “Concavity of the log likelihood,” *Journal of the American Statistical Association*, 76, 103-106. · [DOI 10.1080/01621459.1981.10477613](https://doi.org/10.1080/01621459.1981.10477613)

---

### Result (27.5 Olsen global concavity of reparameterized Tobit log-likelihood)

**Depends on:** Definition (27.3 inverse Mills ratio), Definition (27.5 Tobit maximum likelihood estimator), hansen_2022_probabilitystatistics :: Theorem 5.7

**Regime.** deterministic property of the sample Tobit log-likelihood under Olsen's reparameterization gamma = beta / sigma and nu = 1 / sigma > 0

**Delivers.** global concavity of the reparameterized Tobit log-likelihood ell_n(gamma, nu)

**Statement.**
Computation is improved, as shown by Olsen (1978), if we transform the parameters to $\gamma=\beta / \sigma$ and $v=1 / \sigma$. Then the reparameterized log-likelihood equals

$$
    \ell _ {n}(\gamma, \nu)=\sum _ {Y _ {i}=0} \log \Phi\left(-X _ {i}^{\prime} \gamma\right)+\sum _ {Y _ {i}\gt0} \log (\nu / \sqrt{2 \pi})+\left(-\frac{1}{2}\right) \sum _ {Y _ {i}\gt0}\left(Y _ {i} \nu-X _ {i}^{\prime} \gamma\right)^{2} . \qquad (27.5)
$$

This is the sum of three terms, each of which is globally concave in $(\gamma, \nu)$ (as we now discuss), so $\ell _ {n}(\gamma, \nu)$ is globally concave in $(\gamma, v)$ ensuring global convergence of Newton-based optimizers.

**Proof.**
Indeed, the third term in (27.5) is the negative of a quadratic in $(\gamma, v)$, so is concave. The second term in (27.5) is logarithmic in $\nu$, which is concave. The first term in (27.5) is a function only of $\gamma$ and has second derivative

$$
    \frac{\partial^{2}}{\partial \gamma \partial \gamma^{\prime}} \sum _ {Y _ {i}=0} \log \Phi\left(-X _ {i}^{\prime} \gamma\right)=\sum _ {Y _ {i}=0} X _ {i} X _ {i}^{\prime} \lambda^{\prime}\left(-X _ {i}^{\prime} \gamma\right)
$$

which is negative definite because the Mills ratio satisfies $\lambda^{\prime}(u)\lt0$ (see Theorem 5.7.7 in *Probability and Statistics for Economists*). Hence the first term in (27.5) is concave.

**Note (printed slip).** The passage alternates between Latin italic $v$ (in $\text{'}v = 1/\sigma$', 'concave in $(\gamma, v)$ ensuring', and 'quadratic in $(\gamma, v)$') and Greek $\nu$ (in (27.5), $\text{'}(\gamma, \nu)$', $\text{'}\ell _ n(\gamma, \nu)$', and 'logarithmic in $\nu$') for the same transformed parameter $1/\sigma$.

**Note (addendum).** Mathematical completion: Olsen's (1978) reparameterization $(\gamma, \nu) = (\beta/\sigma, 1/\sigma)$ maps $(\beta, \sigma^{2}) \in ℝ^{k} \times (0, \infty)$ bijectively onto the open convex domain $\Theta _ {\mathrm{Olsen}} := ℝ^{k} \times (0, \infty)$ with smooth inverse $(\beta, \sigma^{2}) = (\gamma/\nu, 1/\nu^{2})$ (`hansen_2022_probabilitystatistics :: Theorem 10.3`). Differentiating $\log\Phi(-X _ {i}'\gamma)$ twice via $\frac{\partial}{\partial\gamma}\log\Phi(-X _ {i}'\gamma) = -\lambda(-X _ {i}'\gamma)X _ {i}$ yields $\frac{\partial^{2}}{\partial\gamma\partial\gamma'}\sum _ {Y _ {i}=0}\log\Phi(-X _ {i}'\gamma) = \sum _ {Y _ {i}=0}\lambda'(-X _ {i}'\gamma)X _ {i}X _ {i}'$, which because $\lambda'(u) = -\lambda(u)(u + \lambda(u)) \in (-1, 0)$ (`hansen_2022_probabilitystatistics :: Theorem 5.7`) is negative semidefinite on $ℝ^{k}$ for every sample (strictly negative definite on $ℝ^{k}$ iff $\lbrace X _ {i} : Y _ {i} = 0\rbrace$ spans $ℝ^{k}$, while its full $(k+1) \times (k+1)$ Hessian in $(\gamma, \nu)$ vanishes on the $\nu$-coordinate). Combining all three terms with $n _ {1} := \sum _ {i=1}^{n}\mathbb{1}\lbrace Y _ {i} \gt 0\rbrace$ gives, for every $d = (d _ {\gamma}', d _ {\nu})' \in ℝ^{k} \times ℝ$, $d'\nabla^{2}\ell _ {n}(\gamma, \nu)d = \sum _ {Y _ {i}=0}\lambda'(-X _ {i}'\gamma)(X _ {i}'d _ {\gamma})^{2} - \frac{n _ {1}}{\nu^{2}}d _ {\nu}^{2} - \sum _ {Y _ {i}\gt0}(Y _ {i}d _ {\nu} - X _ {i}'d _ {\gamma})^{2} \le 0$, establishing global concavity on $ℝ^{k} \times (0, \infty)$; moreover, strict concavity ($d'\nabla^{2}\ell _ {n}(\gamma, \nu)d \lt 0$ for all $d \ne 0$) holds if and only if $n _ {1} \ge 1$ (forcing $d _ {\nu} = 0$ at any zero of the quadratic form) and the full sample design $𝑿 = [X _ {1}, \dots, X _ {n}]'$ has full column rank $k$ (forcing $X _ {i}'d _ {\gamma} = 0$ for all $i = 1, \dots, n$, hence $d _ {\gamma} = 0$; Olsen (1978)). Global convergence of Newton–Raphson further requires existence of an interior maximizer (no separation or exact uncensored fit) and step-size damping to keep ${\nu \gt 0}$, while statistically, concavity on convex $ℝ^{k} \times (0, \infty)$ yields consistency from pointwise LLNs without compact parameter bounds (Newey and McFadden (1994, Theorem 2.7)). By contrast, in the original $(\beta, v)$ parameterization ($v = \sigma^{2} \gt 0$), even when $n _ {1} = n$, $\frac{\partial^{2}}{\partial v^{2}}\ell _ {n}(\beta, v) = \frac{n}{2v^{2}} - \frac{1}{v^{3}}\sum _ {i=1}^{n}(Y _ {i} - X _ {i}'\beta)^{2} \gt 0$ whenever $v \gt \frac{2}{n}\sum _ {i=1}^{n}(Y _ {i} - X _ {i}'\beta)^{2}$, so $\ell _ {n}(\beta, \sigma^{2})$ is never globally concave.

**Note.** The concavity verification immediately follows the statement in Section 27.5. Section 27.5 Tobit Estimator. Source passage: Ch_27/Ch_27.md, lines 184-190; proof lines 191-197; manuscript p. 858.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) Olsen, Randall J. (1978): “Note on the uniqueness of the maximum likelihood estimator for the Tobit model,” *Econometrica*, 46, 1211-1215. · [DOI 10.2307/1911445](https://doi.org/10.2307/1911445)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch27/TobitLikelihood.lean#L42-L79)

---

### Result (27.6 nonparametric identification of censored regression under full support)

**Depends on:** none

**Regime.** nonparametric censored regression Y* = m(X) + e, E[e] = 0, Y = max(Y*, 0), with e ~ F independent of X and m(X) having unbounded support on R

**Delivers.** nonparametric identification of the regression function m(x) and error distribution F(e)

**Statement.**
To investigate this question consider the nonparametric censored regression framework

$$
    \begin{aligned}
    Y^{\ast} & =m(X)+e \cr
    𝔼[e] & =0 \cr
    Y & =\max \left(Y^{\ast}, 0\right)
    \end{aligned}
$$

where $e \sim F$ independent of $X$, and the regression function $m(x)$ and distribution function $F(e)$ are unknown.

This discussion shows that so long as we maintain the assumption that $X$ and $e$ are independent, the regression function $m(x)$ and distribution function $F(e)$ are nonparametrically identified when the CEF $m(X)$ has full support.

**Proof.**
Suppose that the random variable $m(X)$ has unbounded support on the real line (as occurs when $m(X)=X^{\prime} \beta$ and $X$ has an unbounded distribution such as the normal). Then we can find a set $𝒳 \subset ℝ^{k}$ such that for $x \in 𝒳, ℙ[Y=0 \mid X=x]=F(-m(x)) \simeq 0$. We can then imagine taking the subsample of observations for which $X \in 𝒳$. The function $m(x)$ is identified for $x \in 𝒳$, permitting the identification of the distribution $F(e)$. As the censoring probability $ℙ[Y=0 \mid X=x]=F(-m(x))$ is globally identified the function $m(x)$ is globally identified as well.

**Note (addendum).** Mathematical completion (exact hypotheses, counterexample, and rigorous identification-at-infinity proof): Two subtle points are needed to make the heuristic ${\simeq 0}$ argument exact: first, inverting the censoring probability $ℙ[Y = 0 \mid X = x] = F(-m(x))$ alone fails wherever $F$ is flat; second, even using the full conditional distribution of $Y \mid X = x$, global identification of $m(x)$ fails if the error distribution $F$ has a finite upper endpoint $\bar{e} := \sup\lbrace u \in ℝ : F(u) \lt 1\rbrace \lt \infty$—for instance, if $e \sim \mathrm{Uniform}(-1, 1)$ ($𝔼[e] = 0$, $\bar{e} = 1$) independent of $X \sim \mathrm{N}(0, 1)$, then $m _ {1}(x) = x$ and $m _ {2}(x) = x\mathbb{1}\lbrace x \ge -1\rbrace + (2x + 1)\mathbb{1}\lbrace x \lt -1\rbrace$ both have full support $ℝ$ yet produce $\max(m _ {1}(X) + e, 0) = \max(m _ {2}(X) + e, 0)$ identically because $m _ {j}(x) + e \le 0$ a.s. for all $x \lt -1$. Rigorous proof: assume $𝔼\vert e\vert \lt \infty$ with $𝔼[e] = 0$, $e \perp X$, and $m(X)$ is unbounded from above ($\mathop{\mathrm{ess\thinspace sup}}\nolimits m(X) = +\infty$). From $(Y, X)$ we identify $G(y \mid x) := ℙ[Y \le y \mid X = x] = F(y - m(x))$ for all $y \ge 0$ and $\mu _ {Y}(x) := 𝔼[Y \mid X = x] = m(x) + 𝔼[\max(-m(x) - e, 0)]$ ($P _ {X}$-a.e.). Because $h(t) := t + 𝔼[\max(-t - e, 0)]$ is continuous and nondecreasing with $\lim _ {t \to +\infty}(h(t) - t) = \lim _ {t \to +\infty}𝔼[(-t - e)\mathbb{1}\lbrace e \lt -t\rbrace] = 0$ by the Dominated Convergence Theorem ($𝔼\vert e\vert \lt \infty$), $\mathop{\mathrm{ess\thinspace sup}}\nolimits\mu _ {Y}(X) = +\infty$ and $\mu _ {Y}(x _ {j}) - m(x _ {j}) \to 0$ along any support sequence $x _ {j}$ with $\mu _ {Y}(x _ {j}) \to +\infty$. For every continuity point $u \in ℝ$ of $F$, $\mu _ {Y}(x _ {j}) + u \ge 0$ for large $j$ and $G(\mu _ {Y}(x _ {j}) + u \mid x _ {j}) = F(u + \mu _ {Y}(x _ {j}) - m(x _ {j})) \to F(u)$, uniquely determining $F$ on $ℝ$ by right-continuity. With $F$ known, $t _ {1} \lt t _ {2}$ yield $F(y - t _ {1}) = F(y - t _ {2})$ for all $y \ge 0$ iff $F(w + (t _ {2} - t _ {1})) = F(w)$ for all $w \ge -t _ {2}$, which by iterating $F(-t _ {2}) = F(-t _ {2} + k(t _ {2} - t _ {1})) \to 1$ ($k \to \infty$) holds iff $F(-t _ {2}) = 1$ ($t _ {2} \le -\bar{e}$); thus $m(x)$ is identified ($P _ {X}$-a.e.) on $\lbrace x : m(x) \gt -\bar{e}\rbrace = \lbrace x : ℙ[Y \gt 0 \mid X = x] \gt 0\rbrace$, and globally on the support of $X$ whenever $\bar{e} = +\infty$.

**Note.** The identification-at-infinity argument immediately precedes the summary claim in Section 27.6. When full support fails so that $m(X) \leq \bar{m}$ with $F(-\bar{m}) \gt 0$, $F(e)$ is not identified for $e \leq -\bar{m}$ and the location (intercept) of $m(x)$ is not identified. Section 27.6 Identification in Tobit Regression. Source passage: Ch_27/Ch_27.md, lines 208-218, 222-222; proof lines 221-221; manuscript p. 858-859.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch27/CensoredIdentification.lean#L222-L294)

---

### Result (27.6 Powell identification of censored conditional quantiles)

**Depends on:** Definition 24.2

**Regime.** nonparametric censored quantile model Y* = q_tau(X) + e_tau with Q_tau[e_tau &#124; X] = 0 and Y = max(Y*, 0) for tau in (0, 1); no error independence or parametric distribution assumption

**Delivers.** censored conditional quantile equivariance Q_tau[Y &#124; X = x] = max(q_tau(x), 0) and nonparametric identification of q_tau(x) on {x : q_tau(x) > 0}

**Statement.**
The model is

$$
    \begin{aligned}
    Y^{\ast} & =q _ {\tau}(X)+e _ {\tau} \cr
    ℚ _ {\tau}\left[e _ {\tau} \mid X\right] & =0 \cr
    Y & =\max \left(Y^{\ast}, 0\right)
    \end{aligned}
$$

for some $\tau \in(0,1)$. This model defines $q _ {\tau}(x)$ as the $\tau^{th}$ conditional quantile function.

$$
    ℚ _ {\tau}[Y \mid X=x]=\max \left(q _ {\tau}(x), 0\right) .
$$

Consequently the function $q _ {\tau}(x)$ is identified for any $x$ such that $q _ {\tau}(x)\gt0$. This is an important conceptual breakthrough. Powell's result shows that identification of $q _ {\tau}(x)$ does not require the error to be independent of $X$ nor have a known distribution. The key insight is that quantiles, not means, are nonparametrically identified from a censored distribution.

A limitation with Powell's result is that the function $q _ {\tau}(x)$ is only identifed on sub-populations for which censoring does not exceed $\tau {\char"25}$.

**Proof.**
Since quantiles are equivariant to monotone transformations we have the relationship

$$
    ℚ _ {\tau}[Y \mid X=x]=\max \left(q _ {\tau}(x), 0\right) .
$$

Thus the conditional quantile function of $Y$ is the censored quantile function of $Y^{\ast}$. The function $ℚ _ {\tau}[Y \mid X=x]$ is identified from the joint distribution of $(Y, X)$.

**Note (printed slip).** With $\tau \in (0,1)$, the text prints 'censoring does not exceed $\tau {\char"25}$'; read 'censoring probability is less than $\tau$' (or $\text{'}100\tau{\char"25}$').

**Note (addendum).** Mathematical completion: Because $Y = \max(Y^{\ast}, 0)$ has an atom $ℙ[Y = 0 \mid X = x] = F _ {Y^{\ast} \mid X}(0 \mid x)$ at ${0}$, the continuous-variable equality $ℙ[Y \le q \mid X = x] = \tau$ in `Definition 24.2` has no solution $q \in ℝ$ whenever $F _ {Y^{\ast} \mid X}(0 \mid x) \gt \tau$ (since $F _ {Y \mid X}(y \mid x)$ jumps from ${0}$ for $y \lt 0$ to $F _ {Y^{\ast} \mid X}(0 \mid x) \gt \tau$ at $y = 0$). Formalizing $ℚ _ {\tau}[Y \mid X = x] = \max(q _ {\tau}(x), 0)$ everywhere requires the generalized left-continuous quantile operator $ℚ _ {\tau}[W \mid X = x] := \inf\lbrace y \in ℝ : F _ {W \mid X}(y \mid x) \ge \tau\rbrace$ for $\tau \in (0, 1)$ (compare `Result (24.4 monotone equivariance of conditional quantiles)`). Proof: let $F^{\ast}(y \mid x) := F _ {Y^{\ast} \mid X}(y \mid x)$ and $q _ {\tau}(x) := ℚ _ {\tau}[Y^{\ast} \mid X = x]$ (under $ℚ _ {\tau}[e _ {\tau} \mid X = x] = 0$). Since $\lbrace\max(Y^{\ast}, 0) \le y\rbrace$ equals $\emptyset$ for $y \lt 0$ and $\lbrace Y^{\ast} \le y\rbrace$ for $y \ge 0$, we have $F _ {Y \mid X}(y \mid x) = 0 \lt \tau$ for $y \lt 0$ and $F _ {Y \mid X}(y \mid x) = F^{\ast}(y \mid x)$ for $y \ge 0$. By right-continuity of $F^{\ast}(\cdot \mid x)$, $q _ {\tau}(x) \le 0 \iff F^{\ast}(0 \mid x) \ge \tau$: if $F^{\ast}(0 \mid x) \ge \tau$, then $\lbrace y \in ℝ : F _ {Y \mid X}(y \mid x) \ge \tau\rbrace = [0, \infty)$ has infimum $0 = \max(q _ {\tau}(x), 0)$; if $F^{\ast}(0 \mid x) \lt \tau$ (so $q _ {\tau}(x) \gt 0$), then $F _ {Y \mid X}(y \mid x) \lt \tau$ for all $y \le 0$ and $\lbrace y \in ℝ : F _ {Y \mid X}(y \mid x) \ge \tau\rbrace = \lbrace y \in ℝ : F^{\ast}(y \mid x) \ge \tau\rbrace$, whose infimum is $q _ {\tau}(x) = \max(q _ {\tau}(x), 0) \gt 0$ (Powell (1984); Powell (1986)). When $F _ {e _ {\tau} \mid X}(\cdot \mid x)$ is continuous and strictly increasing in a neighborhood of ${0}$, $q _ {\tau}(x)$ is unique and satisfies $ℙ[Y \le q _ {\tau}(x) \mid X = x] = \tau$ on $\lbrace x : q _ {\tau}(x) \gt 0\rbrace = \lbrace x : ℚ _ {\tau}[Y \mid X = x] \gt 0\rbrace$, identifying $q _ {\tau}(x)$ there without error independence, symmetry, or homoskedasticity.

**Note.** The monotone-equivariance derivation sits between the model display and the identification conclusion in Section 27.6. Section 27.6 Identification in Tobit Regression. Source passage: Ch_27/Ch_27.md, lines 228-238, 241-243, 246-248; proof lines 239-245; manuscript p. 859.

**Note (references).** (1) Powell, James L. (1984): “Least absolute deviations estimation for the censored regression model,” *Journal of Econometrics*, 25, 303-325. · [DOI 10.1016/0304-4076(84)90004-6](https://doi.org/10.1016/0304-4076%2884%2990004-6) (2) Powell, James L. (1986): “Censored regression quantiles,” *Journal of Econometrics*, 32, 143-155. · [DOI 10.1016/0304-4076(86)90016-3](https://doi.org/10.1016/0304-4076%2886%2990016-3)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch27/CensoredQuantiles.lean#L27-L70)

---

### Definition (27.7 censored least absolute deviations estimator)

**Depends on:** Definition 24.1

**Statement.**
The model in Powell (1984) is censored median regression:

$$
    \begin{aligned}
    Y^{\ast} & =X^{\prime} \beta+e \cr
    \mathop{\mathrm{med}}\nolimits[e \mid X] & =0 \cr
    Y & =\max \left(Y^{\ast}, 0\right) .
    \end{aligned}
$$

In this model $Y^{\ast}$ is latent with med $\left[Y^{\ast} \mid X\right]=X^{\prime} \beta$ and $Y$ is censored at zero. As described in the previous section the equivariance property of the median implies that the conditional median of $Y$ equals

$$
    \mathop{\mathrm{med}}\nolimits[Y \mid X]=\max \left(X^{\prime} \beta, 0\right) .
$$

This is a parametric but nonlinear median regression model for $Y$.

The appropriate estimator for median regression is least absolute deviations (LAD). The **censored least absolute deviations (CLAD)** criterion is

$$
    M _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n}\left\vert Y _ {i}-\max \left(X _ {i}^{\prime} \beta, 0\right)\right\vert .
$$

The CLAD estimator minimizes $M _ {n}(\beta)$

$$
    \widehat{\beta} _ {\mathrm{CLAD}}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} M _ {n}(\beta) .
$$

**Note (addendum).** Mathematical completion: Non-convexity of $M _ {n}(\beta)$ holds even for a single uncensored observation $(X _ {1}, Y _ {1}) = (1, 2)$, where $g(\beta) := \vert2 - \max(\beta, 0)\vert$ satisfies $g(-2) = 2$, $g(2) = 0$, and $g(0) = 2 \gt 1 = \frac{1}{2}g(-2) + \frac{1}{2}g(2)$ (with flat zero derivative on $(-\infty, 0){}$); moreover, minimizing $M _ {n}(\beta)$ is not algebraically equivalent to minimizing $\frac{1}{n}\sum _ {i=1}^{n}\mathbb{1}\lbrace X _ {i}'\beta \gt 0\rbrace\vert Y _ {i} - X _ {i}'\beta\vert$, since the omitted sum $\frac{1}{n}\sum _ {i=1}^{n}\mathbb{1}\lbrace X _ {i}'\beta \le 0\rbrace\vert Y _ {i}\vert$ depends on $\beta$ and vanishes trivially at $\beta = 0$. Subtracting the $\beta$-free baseline $\vert Y _ {i} - \max(X _ {i}'\beta _ {0}, 0)\vert$ leaves $\mathop{\mathrm{argmin}}\nolimits _ {\beta} M _ {n}(\beta)$ unchanged while bounding $\bigl\vert\vert Y - \max(X'\beta, 0)\vert - \vert Y - \max(X'\beta _ {0}, 0)\vert\bigr\vert \le \vert\max(X'\beta, 0) - \max(X'\beta _ {0}, 0)\vert \le \Vert X\Vert\thinspace\Vert\beta - \beta _ {0}\Vert$, so on any compact $ℬ \subset ℝ^{k}$ containing $\beta _ {0}$, i.i.d. sampling, $𝔼\Vert X\Vert \lt \infty$ (with no moment condition on $Y$ or $e$), a unique conditional median of $e \mid X$ at ${0}$, and positive-definite uncensored design $𝔼[\mathbb{1}\lbrace X'\beta _ {0} \gt 0\rbrace XX'] \gt 0$ yield $\widehat{\beta} _ {\mathrm{CLAD}} \xrightarrow{p} \beta _ {0}$ (Powell (1984, Theorem 1); Newey and McFadden (1994, Theorem 2.11)). If in addition $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(ℬ)$, $𝔼\Vert X\Vert^{2} \lt \infty$, $ℙ[X'\beta _ {0} = 0] = 0$, $f _ {e \mid X}(e \mid X)$ is continuous near ${0}$ and uniformly bounded, and $𝑸 _ {0.5}^{\mathrm{c}} := 𝔼[\mathbb{1}\lbrace X'\beta _ {0} \gt 0\rbrace f _ {e \mid X}(0 \mid X)XX'] \gt 0$, then $\sqrt{n}(\widehat{\beta} _ {\mathrm{CLAD}} - \beta _ {0}) \xrightarrow{d} \mathrm{N}\bigl(0, \frac{1}{4}(𝑸 _ {0.5}^{\mathrm{c}})^{-1}𝔼[\mathbb{1}\lbrace X'\beta _ {0} \gt 0\rbrace XX'] (𝑸 _ {0.5}^{\mathrm{c}})^{-1}\bigr)$ (Powell (1984, Theorem 2); `Theorem 22.6`; Newey and McFadden (1994, Theorem 7.1)), remaining consistent and asymptotically normal under arbitrary conditional heteroskedasticity and non-normality.

**Note.** The CLAD criterion $M _ n(\beta)$ is continuous and faceted with discontinuous first derivatives, but is not globally convex. Section 27.7 CLAD and CQR Estimators. Source passage: Ch_27/Ch_27.md, lines 260-288; manuscript p. 860.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (2) Powell, James L. (1984): “Least absolute deviations estimation for the censored regression model,” *Journal of Econometrics*, 25, 303-325. · [DOI 10.1016/0304-4076(84)90004-6](https://doi.org/10.1016/0304-4076%2884%2990004-6)

---

[Next part](part_02.md)
