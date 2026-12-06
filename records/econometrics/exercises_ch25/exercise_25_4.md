[Econometrics: records](../README.md) / [`exercises_ch25`](README.md)

### Exercise 25.4

**Depends on:** Definition (25.3 binary choice index model), Definition (25.5 binary choice log-likelihood and MLE)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.4** Verify (25.5), that $\pi(Y \mid X)=G\left(Z^{\prime} \beta\right)$.

**Referenced equations:**

$$
    \pi(Y \mid X)=G\left(X^{\prime} \beta\right)^{Y}\left(1-G\left(X^{\prime} \beta\right)\right)^{1-Y}=G\left(X^{\prime} \beta\right)^{Y} G\left(-X^{\prime} \beta\right)^{1-Y}=G\left(Z^{\prime} \beta\right) \qquad (25.5)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Verification of (25.5) requires $Y \in \lbrace0, 1\rbrace$, $Z = X\mathbb{1}\lbrace Y = 1\rbrace - X\mathbb{1}\lbrace Y = 0\rbrace$, zero-symmetry $G(-u) = 1 - G(u)$ of the link function for all $u \in ℝ$, and $0 \lt G(X^{\prime}\beta) \lt 1$ (or the boundary convention $0^{0} := 1$ if $G(X^{\prime}\beta) \in \lbrace0, 1\rbrace$).

**Note.** Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 756-756; manuscript p. 827.
