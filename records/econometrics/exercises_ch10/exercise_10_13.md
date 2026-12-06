[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.13

**Depends on:** Definition (10.19 percentile-t interval), Definition (10.19 bootstrap t-ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.13** Show that if the percentile-t interval for $\beta$ is $[L, U]$ then the percentile-t interval for $a+c \beta$ is $[a+b L, a+b U]$.

**Note (printed slip).** The exercise transforms $\beta$ to $a+c \beta$ but prints the interval as $[a+b L, a+b U]$. The letters $b$ and $c$ are the same constant: read $[a+c L, a+c U]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Read the target interval as $[a + c L, a + c U]$ (fixing the printed letter $b \mapsto c$), and assume: (i) $c \gt 0$ (for $c \lt 0$, the endpoints swap to $[a + c U, a + c L]$), (ii) $s(\widehat{\beta}) \gt 0$ and $s(\widehat{\beta}^\ast) \gt 0$ on all $B$ draws, and (iii) the standard-error functional is scale-equivariant, $s(a + c\widehat{\beta}) = c s(\widehat{\beta})$ and $s(a + c\widehat{\beta}^\ast) = c s(\widehat{\beta}^\ast)$, evaluated on the same $B$ bootstrap samples.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1813-1813; manuscript p. 302.
