[Econometrics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.10

**Depends on:** Definition (2.21 covariance matrix), Theorem 2.9, Definition (2.18 linear projection model)

**Regime.** Population linear projection with a separate intercept and nonsingular regressor covariance, inherited: Assumption 2.1.

**Delivers.** Intercept from the means and slope vector from the covariance matrix and cross-covariance.

**Statement.**
**Theorem 2.10** In the linear projection model $Y=X^{\prime} \beta+\alpha+e$,

$$
    \alpha=\mu _ {Y}-\mu _ {X}^{\prime} \beta \qquad (2.39)
$$

and

$$
    \beta=\mathop{\mathrm{var}}\nolimits[X]^{-1} \mathop{\mathrm{cov}}\nolimits(X, Y) . \qquad (2.40)
$$

**Referenced equations:**

$$
    𝔼[e]=0 . \qquad (2.28)
$$

**Proof.**
Sometimes it is useful to separate the constant from the other regressors and write the linear projection equation in the format

$$
    Y=X^{\prime} \beta+\alpha+e \qquad (2.37)
$$

where $\alpha$ is the intercept and $X$ does not contain a constant.

Taking expectations of this equation, we find

$$
    𝔼[Y]=𝔼\left[X^{\prime} \beta\right]+𝔼[\alpha]+𝔼[e]
$$

or $\mu _ {Y}=\mu _ {X}^{\prime} \beta+\alpha$ where $\mu _ {Y}=𝔼[Y]$ and $\mu _ {X}=𝔼[X]$, since $𝔼[e]=0$ from (2.28). (While $X$ does not contain a constant, the equation does so (2.28) still applies.) Rearranging, we find $\alpha=\mu _ {Y}-\mu _ {X}^{\prime} \beta$. Subtracting this equation from (2.37) we find

$$
    Y-\mu _ {Y}=\left(X-\mu _ {X}\right)^{\prime} \beta+e, \qquad (2.38)
$$

a linear equation between the centered variables $Y-\mu _ {Y}$ and $X-\mu _ {X}$. (They are centered at their means so are mean-zero random variables.) Because $X-\mu _ {X}$ is uncorrelated with $e$, (2.38) is also a linear projection. Thus by the formula for the linear projection model,

$$
    \begin{aligned}
    \beta & =\left(𝔼\left[\left(X-\mu _ {X}\right)\left(X-\mu _ {X}\right)^{\prime}\right]\right)^{-1} 𝔼\left[\left(X-\mu _ {X}\right)\left(Y-\mu _ {Y}\right)\right] \cr
    & =\mathop{\mathrm{var}}\nolimits[X]^{-1} \mathop{\mathrm{cov}}\nolimits(X, Y)
    \end{aligned}
$$

a function only of the covariances ${ }^{10}$ of $X$ and $Y$.

**Note (addendum).** Mathematical completion (Schur-complement equivalence of `Assumption 2.1` and centered-projection rigor): In (2.37), $X \in ℝ^{k}$ denotes the non-constant covariates and the full regressor vector is $\tilde{X} := (X^{\prime}, 1)^{\prime} \in ℝ^{k+1}$. Verify that `Assumption 2.1` holds for $(Y, \tilde{X})$ if and only if $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$ (since $𝔼\Vert\tilde{X}\Vert^{2} = 𝔼\Vert X\Vert^{2} + 1$), and $\mathop{\mathrm{var}}\nolimits[X] \gt 0$: partitioning $𝑸 _ {\tilde{X}\tilde{X}} = \bigl[\substack{𝔼[XX^{\prime}]\cr \mu _ {X}^{\prime}}\mkern4mu \substack{\mu _ {X}\cr 1}\bigr]$, its block UDL congruence factorization (`Result (A.6 partitioned matrix inverse)`; Horn and Johnson (2012, Theorem 7.7.7)) is $𝑸 _ {\tilde{X}\tilde{X}} = \bigl[\substack{𝑰 _ {k}\cr 𝟎}\mkern4mu \substack{\mu _ {X}\cr 1}\bigr]\bigl[\substack{\mathop{\mathrm{var}}\nolimits[X]\cr 𝟎}\mkern4mu \substack{𝟎\cr 1}\bigr]\bigl[\substack{𝑰 _ {k}\cr \mu _ {X}^{\prime}}\mkern4mu \substack{𝟎\cr 1}\bigr]$ because the Schur complement of $[1] \gt 0$ is $𝔼[XX^{\prime}] - \mu _ {X}\mu _ {X}^{\prime} = \mathop{\mathrm{var}}\nolimits[X]$! Hence $𝑸 _ {\tilde{X}\tilde{X}} \gt 0 \iff \mathop{\mathrm{var}}\nolimits[X] \gt 0$ (no non-zero $c \in ℝ^{k}$ makes $c^{\prime}X$ $ℙ$-almost surely constant; `hansen_2022_probabilitystatistics :: Theorem 4.21`). In the proof, $𝔼[\tilde{X}e] = 0$ gives both $𝔼[X e] = 0$ and $𝔼[e] = 0$, whence $𝔼[(X - \mu _ {X})e] = 𝔼[Xe] - \mu _ {X}𝔼[e] = 0$; multiplying $Y - \mu _ {Y} = (X - \mu _ {X})^{\prime}\beta + e$ on the left by $X - \mu _ {X}$, taking expectations, and inverting $\mathop{\mathrm{var}}\nolimits[X] \gt 0$ yields $\beta = \mathop{\mathrm{var}}\nolimits[X]^{-1}\mathop{\mathrm{cov}}\nolimits(X, Y)$ directly (that is, the projection formula applies to the centered regressor because $X - \mu _ {X}$ itself satisfies `Assumption 2.1` on $ℝ^{k}$ with $𝔼[(X - \mu _ {X})(X - \mu _ {X})^{\prime}] = \mathop{\mathrm{var}}\nolimits[X] \gt 0$).

**Note.** The paragraphs before the theorem take expectations, center the variables, and apply the projection formula. Section 2.21 Regression Coefficients. Source passage: Ch_02/Ch_02.md, lines 1296-1306; proof lines 1265-1294; manuscript p. 41.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L376-L533)
