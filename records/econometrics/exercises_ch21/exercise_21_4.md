[Econometrics: records](../README.md) / [`exercises_ch21`](README.md)

### Exercise 21.4

**Depends on:** Definition (21.4 local linear sharp RDD estimator), Definition (21.8 simple rectangular-kernel RDD estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.4 Explain why equation (21.4) estimated on the subsample for which $\vert X-c\vert \leq h$ is identical to a local linear regression with a Rectangular bandwidth.

**Referenced equations:**

$$
    Y=\beta _ {0}+\beta _ {1} X+\beta _ {3}(X-c) D+\theta D+e \qquad (21.4)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret "Rectangular bandwidth" as the unnormalized closed-support Rectangular kernel $K _ {0}(u) = \frac{1}{2}\mathbb{1}\lbrace\vert u\vert \le 1\rbrace$ at bandwidth $h \gt 0$ (matching the weak inequality $\vert X _ {i} - c\vert \le h$, or assume $ℙ[\vert X _ {i} - c\vert = h] = 0$ when comparing with strict $\vert u\vert \lt 1$ or normalized Rectangular bandwidth $h/\sqrt{3}$), assume at least two distinct $X _ {i}$ values lie in $[c - h, c)$ and at least two lie in $[c, c + h]$ so both estimators are uniquely defined, and compare the point estimator $\widehat{\theta}$.

**Note.** Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 363-363; manuscript p. 758.
