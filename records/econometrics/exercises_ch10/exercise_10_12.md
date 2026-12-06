[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.12

**Depends on:** Definition (10.17 bias-corrected percentile interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.12** Take $p^{\ast}$ as defined in (10.22) for the BC percentile interval. Show that it is invariant to replacing $\theta$ with $g(\theta)$ for any strictly monotonically increasing transformation $g(\theta)$. Does this extend to $z _ {0}^{\ast}$ as defined in (10.23)?

**Referenced equations:**

$$
    p^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace\widehat{\theta} _ {b}^{\ast} \leq \widehat{\theta}\right\rbrace \qquad (10.22)
$$

$$
    z _ {0}=\Phi^{-1}\left(p^{\ast}\right) . \qquad (10.23)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): For $z _ 0^\ast = \Phi^{-1}(p^\ast)$ in (10.23) to be finite-valued in $ℝ$, assume $0 \lt p^\ast \lt 1$ (i.e. at least one bootstrap draw satisfies $\widehat{\theta} _ b^\ast \le \widehat{\theta}$ and at least one satisfies $\widehat{\theta} _ b^\ast \gt \widehat{\theta}$).

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1811-1811; manuscript p. 302.
