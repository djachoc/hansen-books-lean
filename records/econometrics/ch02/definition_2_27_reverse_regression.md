[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.27 reverse regression)

**Depends on:** Definition 2.5

**Statement.**
Galton noticed another interesting feature of the bivariate distribution. There is nothing special about a regression of $Y$ on $X$. We can also regress $X$ on $Y$. (In his heredity example this is the best linear predictor of the height of parents given the height of their children.) This regression takes the form

$$
    X=Y \beta^{\ast}+\alpha^{\ast}+e^{\ast} . \qquad (2.50)
$$

This is sometimes called the **reverse regression**. In this equation, the coefficients $\alpha^{\ast}, \beta^{\ast}$ and error $e^{\ast}$ are defined by linear projection.

**Note (addendum).** Mathematical completion: Existence and uniqueness of the reverse projection coefficients $(\beta^{\ast}, \alpha^{\ast})$ in (2.50) via `Theorem 2.10` (interchanging $X$ and $Y$) require $𝔼[X^{2}] \lt \infty$, $𝔼[Y^{2}] \lt \infty$, and strict outcome non-degeneracy $\mathop{\mathrm{var}}\nolimits[Y] \gt 0$ (if $Y$ is $ℙ$-almost surely constant, the forward projection of $Y$ on $X$ exists with $\beta = 0$ whenever $\mathop{\mathrm{var}}\nolimits[X] \gt 0$, whereas the reverse design matrix for $(Y, 1)^{\prime}$ is singular).

**Note.** Section 2.27 Reverse Regression. Source passage: Ch_02/Ch_02.md, lines 1569-1575; manuscript p. 46.
