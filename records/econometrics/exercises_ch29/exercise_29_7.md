[Econometrics: records](../README.md) / [`exercises_ch29`](README.md)

### Exercise 29.7

**Depends on:** Definition (29.8 Lasso estimator), Exercise 29.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.7** Repeat the previous question for Lasso regression. Show that the Lasso coefficient estimates $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ are individually indeterminate but their sum satisfies $\widehat{\beta} _ {1}+\widehat{\beta} _ {2}=\widehat{\beta} _ {\text {Lasso }}$, the coefficients from the Lasso regression of $𝒀$ on $𝑿$.

**Note (addendum).** Mathematical completion (problem hypotheses): For $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ to be individually indeterminate, assume ${\lambda \gt 0}$ and $\Vert2𝑿^{\prime}𝒀\Vert _ {\infty} \gt \lambda$ so that $\widehat{\beta} _ {\mathrm{Lasso}} \ne 𝟎$ (if $\Vert2𝑿^{\prime}𝒀\Vert _ {\infty} \le \lambda$, then $\widehat{\beta} _ {\mathrm{Lasso}} = 𝟎$ and $\widehat{\beta} _ {1} = \widehat{\beta} _ {2} = 𝟎$ is uniquely determined); also assume $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℝ^{p}}\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$ on $(𝒀, 𝑿)$ is a singleton, or else interpret $\widehat{\beta} _ {1} + \widehat{\beta} _ {2} = \widehat{\beta} _ {\mathrm{Lasso}}$ as equality between the set of sums $\lbrace\widehat{\beta} _ {1} + \widehat{\beta} _ {2}\rbrace$ of augmented Lasso minimizers and the set of Lasso minimizers on $(𝒀, 𝑿)$.

**Note.** Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1265-1265; manuscript p. 956.
