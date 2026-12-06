[Econometrics: records](../README.md) / [`exercises_ch25`](README.md)

### Exercise 25.14

**Depends on:** Definition (25.2 response probability), Definition (25.3 probit model), Definition (25.4 latent variable binary choice model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.14** Take the heteroskedastic nonparametric binary choice model

$$
    \begin{aligned}
    & Y^{\ast}=m(X)+e \cr
    & \quad e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}(X)\right) \cr
    & Y=Y^{\ast} \mathbb{1}\left\lbrace Y^{\ast}\gt0\right\rbrace .
    \end{aligned}
$$

The observables are $\left\lbrace Y _ {i}, X _ {i}: i=1, \ldots, n\right\rbrace$. The functions $m(x)$ and $\sigma^{2}(x)$ are nonparametric.

(a) Find a formula for the response probability .
(b) Are $m(x)$ and $\sigma^{2}(x)$ both identified? Explain.
(c) Find a normalization which achieves identification.
(d) Given your answer to part (c), does it make sense to "allow for heteroskedasticity" in the binary choice model? Explain?

**Note (printed slip).** The third equation of the display prints $Y = Y^{\ast} \mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace$ (a censored Tobit outcome); for the stated binary choice model and parts (a)-(d), read $Y = \mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace$.

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to reading $Y = \mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace$ for the binary outcome, assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d., $m : 𝒳 \to ℝ$ and $\sigma^{2} : 𝒳 \to (0, \infty)$ are Borel measurable on the support $𝒳$ of $X$, and $\sigma^{2}(x) \gt 0$ strictly (with $\sigma(x) := +\sqrt{\sigma^{2}(x)} \gt 0$) for all $x \in 𝒳$ so the conditional normal law $\mathrm{N}(0, \sigma^{2}(x))$ is nondegenerate and standardized ratios are well-defined.

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 792-807; manuscript p. 828.
