[Econometrics: records](../README.md) / [`exercises_ch05`](README.md)

### Exercise 5.10

**Depends on:** Result (5.13 normal regression log-likelihood ratio), Definition (5.13 joint exclusion restriction)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.10** Show that the test "Reject $ℍ _ {0}$ if $\mathrm{LR} \geq c _ {1}$ " for LR defined in (5.18), and the test "Reject $ℍ _ {0}$ if $\mathrm{F} \geq c _ {2}$ " for F defined in (5.19), yield the same decisions if $c _ {2}=\left(\exp \left(c _ {1} / n\right)-1\right)(n-k) / q$. Does this mean that the two tests are equivalent?

**Referenced equations:**

$$
    \begin{aligned}
    \mathrm{LR} & =2\left(\ell _ {n}\left(\widehat{\beta}, \widehat{\sigma}^{2}\right)-\ell _ {n}\left(\widetilde{\beta} _ {1}, \widetilde{\sigma}^{2}\right)\right) \cr
    & =2\left(\left(-\frac{n}{2} \log \left(2 \pi \widehat{\sigma}^{2}\right)-\frac{n}{2}\right)-\left(-\frac{n}{2} \log \left(2 \pi \widetilde{\sigma}^{2}\right)-\frac{n}{2}\right)\right) \cr
    & =n \log \left(\frac{\widetilde{\sigma}^{2}}{\widehat{\sigma}^{2}}\right) . \qquad (5.18)
    \end{aligned}
$$

$$
    \mathrm{F}=\frac{\left(\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}\right) / q}{\widehat{\sigma}^{2} /(n-k)} . \qquad (5.19)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \gt k = k _ {1} + q$ with $q \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $c _ {1} \ge 0$, and strictly positive unconstrained residual variance $\widehat{\sigma}^{2} \gt 0$ (which holds almost surely under `Definition (5.5 normal regression model)` when $\sigma^{2} \gt 0$, preventing division by zero in $\widetilde{\sigma}^{2}/\widehat{\sigma}^{2}$ and in (5.19)).

**Note.** Asks for the equivalence accompanying (5.19). The two statistics are given by the cited displays. Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 731-731; manuscript p. 154.
