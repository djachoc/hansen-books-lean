[Econometrics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.8

**Depends on:** Definition (15.2 vector autoregressive model), Definition (15.7 p-th order vector autoregression and characteristic roots)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.8** Let $Y _ {t}=\left(Y _ {1 t}, Y _ {2 t}\right)^{\prime}$ be ${2 \times 1}$ and consider a VAR(2) model. Suppose $Y _ {2 t}$ does not Granger-cause $Y _ {1 t}$. What are the implications for the VAR coefficient matrices $𝑨 _ {1}$ and $𝑨 _ {2}$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ t) _ {t \in ℤ}$ is a causal stationary $\mathop{\mathrm{VAR}}\nolimits(2)$ (`Theorem 15.7`: all roots of $\det(𝑰 _ 2 - 𝑨 _ 1 z - 𝑨 _ 2 z^2) = 0$ satisfy $\vert r\vert \gt 1$) with innovations $e _ t$ satisfying $𝔼[e _ t \mid ℱ _ {t-1}] = 0$ for $ℱ _ {t-1} = \sigma(Y _ {t-1}, Y _ {t-2}, \dots)$ (matching conditional-mean Granger non-causality in `Definition (14.44 Granger causality)`, or white noise for linear-projection Granger non-causality) and nonsingular covariance $0 \lt \Sigma = 𝔼[e _ t e _ t^{\prime}] \lt \infty$ so $𝑨 _ 1$ and $𝑨 _ 2$ are uniquely identified (`Theorem 15.8`).

**Note.** Uses the definition of Granger non-causality from Section 14.42. Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1305-1305; manuscript p. 546.
