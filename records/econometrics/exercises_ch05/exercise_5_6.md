[Econometrics: records](../README.md) / [`exercises_ch05`](README.md)

### Exercise 5.6

**Depends on:** Theorem 5.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.6** In the normal regression model show that the leave-one out prediction errors $\widetilde{e} _ {i}$ and the standardized residuals $\overline{e} _ {i}$ are independent of $\widehat{\beta}$, conditional on $𝑿$.

**Referenced equations:**

$$
    \widetilde{𝒆}=𝑴^{\ast} \widehat{𝒆} . \qquad (3.45)
$$

$$
    \overline{𝒆}=\left(\bar{e} _ {1}, \ldots, \bar{e} _ {n}\right)^{\prime}=𝑴^{\ast 1 / 2} 𝑴𝒆 . \qquad (4.29)
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: Use (3.45) and (4.29).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \gt k \ge 1$ mutually independent observations in `Definition (5.5 normal regression model)` and condition on a design realization $𝑿$ satisfying both $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ and $h _ {ii} = X _ {i}'(𝑿'𝑿)^{-1}X _ {i} \lt 1$ for every $i \in \lbrace1, \dots, n\rbrace$ (equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-i)}) = k$ for every leave-one-out design matrix $𝑿 _ {(-i)}$, so the diagonal entries $(1 - h _ {i i})^{-1}$ and $(1 - h _ {i i})^{-1/2}$ of $𝑴^{\ast}$ and $𝑴^{\ast1/2}$ in (3.45) and (4.29) do not divide by zero).

**Note.** Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 721-721; manuscript p. 153.
