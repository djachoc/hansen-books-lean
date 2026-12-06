[Probability and Statistics: records](../README.md) / [`exercises_ch11`](README.md)

### Exercise 11.2

**Depends on:** Definition (11.5 central moments and sample analogs), Result (11.5 central moment variance), Result (11.4 smooth function inference)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.2** The skewness of a random variable is

$$
    \text { skew }=\frac{\mu _ {3}}{\sigma^{3}}
$$

where $\mu _ {3}$ is the third central moment.

(a) Propose a plug-in moment estimator $\widehat{\text { skew }}$ for skew.

(b) Find the variance of the asymptotic distribution of $\sqrt{n}\left(\widehat{\text { skew }}-\text{skew}\right)$.

(c) Propose an estimator of the asymptotic variance of $\widehat{\text { skew }}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. scalar random variables with $n \ge 2$. Well-posedness of population skewness requires $𝔼\vert X\vert^{3} \lt \infty$ and $\sigma = \sqrt{\mathop{\mathrm{var}}\nolimits[X]} \gt 0$ (with the sample estimator defined on $\lbrace\widehat{\sigma} \gt 0\rbrace$), while parts (b) and (c) via `Result (11.4 smooth function inference)` require $𝔼[X^{6}] \lt \infty$ and $\sigma^{2} \gt 0$.

**Note.** Section 11.16 Exercises. Source passage: Ch_11/Ch_11.md, lines 1145-1157; manuscript p. 246-247.
