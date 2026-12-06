[Econometrics: records](../README.md) / [`exercises_ch03`](README.md)

### Exercise 3.16

**Depends on:** Definition (3.14 coefficient of determination), Definition 3.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.16** Consider two least squares regressions

$$
    𝒀=𝑿 _ {1} \widetilde{\beta} _ {1}+\widetilde{𝒆}
$$

and

$$
    𝒀=𝑿 _ {1} \widehat{\beta} _ {1}+𝑿 _ {2} \widehat{\beta} _ {2}+\widehat{𝒆} .
$$

Let $R _ {1}^{2}$ and $R _ {2}^{2}$ be the $R$-squared from the two regressions. Show that $R _ {2}^{2} \geq R _ {1}^{2}$. Is there a case (explain) when there is equality $R _ {2}^{2}=R _ {1}^{2}$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝑿 _ {1} \in ℝ^{n \times k _ {1}}$ and $𝑿 _ {2} \in ℝ^{n \times k _ {2}}$ ($k _ {1}, k _ {2} \ge 1$, $n \ge k _ {1} + k _ {2}$) with $\mathop{\mathrm{rank}}\nolimits([𝑿 _ {1}\mkern5mu 𝑿 _ {2}]) = k _ {1} + k _ {2}$, $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$ so $R _ {1}^{2}$ and $R _ {2}^{2}$ are defined, and $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝑿 _ {1})$ so the two centered expressions in `Definition (3.14 coefficient of determination)` coincide in both regressions.

**Note.** Asks for a proof of the monotonicity of R-squared in nested regressions and for its equality case. Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1505-1517; manuscript p. 95.
