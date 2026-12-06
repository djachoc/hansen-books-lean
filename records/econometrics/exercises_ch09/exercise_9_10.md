[Econometrics: records](../README.md) / [`exercises_ch09`](README.md)

### Exercise 9.10

**Depends on:** Definition (9.2 absolute t-statistic), Exercise 7.8, Theorem 6.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.10** In Exercise 7.8 you showed that $\sqrt{n}\left(\widehat{\sigma}^{2}-\sigma^{2}\right) \xrightarrow[d]{ } \mathrm{N}(0, V)$ as $n \rightarrow \infty$ for some $V$. Let $\widehat{V}$ be an estimator of $V$.

(a) Using this result construct a t-statistic for $ℍ _ {0}: \sigma^{2}=1$ against $ℍ _ {1}: \sigma^{2} \neq 1$.

(b) Using the Delta Method find the asymptotic distribution of $\sqrt{n}(\widehat{\sigma}-\sigma)$.

(c) Use the previous result to construct a t-statistic for $ℍ _ {0}: \sigma=1$ against $ℍ _ {1}: \sigma \neq 1$.

(d) Are the null hypotheses in (a) and (c) the same or are they different? Are the tests in (a) and (c) the same or are they different? If they are different, describe a context in which the two tests would give contradictory results.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $\lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$ satisfying `Assumption 7.2` (as in `Exercise 7.8`), strictly positive error variance $\sigma^{2} = 𝔼[e^{2}] \gt 0$ (so $u \mapsto \sqrt{u}$ is continuously differentiable at $\sigma^{2}$), non-degenerate fourth-moment variance $V = \mathop{\mathrm{var}}\nolimits[e^{2}] \gt 0$, and consistency $\widehat{V} \xrightarrow{p} V$ with $\widehat{V} \gt 0$ w.p.a. 1.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1121-1129; manuscript p. 251.
