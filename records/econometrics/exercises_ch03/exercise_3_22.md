[Econometrics: records](../README.md) / [`exercises_ch03`](README.md)

### Exercise 3.22

**Depends on:** Theorem 3.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.22** You estimate a least squares regression

$$
    Y _ {i}=X _ {1 i}^{\prime} \widetilde{\beta} _ {1}+\widetilde{u} _ {i}
$$

and then regress the residuals on another set of regressors

$$
    \widetilde{u} _ {i}=X _ {2 i}^{\prime} \widetilde{\beta} _ {2}+\widetilde{e} _ {i}
$$

Does this second regression give you the same estimated coefficients as from estimation of a least squares regression on both set of regressors?

$$
    Y _ {i}=X _ {1 i}^{\prime} \widehat{\beta} _ {1}+X _ {2 i}^{\prime} \widehat{\beta} _ {2}+\widehat{e} _ {i}
$$

In other words, is it true that $\widetilde{\beta} _ {2}=\widehat{\beta} _ {2}$ ? Explain your reasoning.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge k _ {1} + k _ {2}$ ($k _ {1}, k _ {2} \ge 1$) and $\mathop{\mathrm{rank}}\nolimits([𝑿 _ {1}\mkern5mu 𝑿 _ {2}]) = k _ {1} + k _ {2}$ (which implies $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1}) = k _ {1}$ and $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {2}) = k _ {2}$) so that $\widetilde{\beta} _ {1}$, $\widetilde{\beta} _ {2}$, and $(\widehat{\beta} _ {1}, \widehat{\beta} _ {2})$ are all uniquely defined.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1555-1573; manuscript p. 96.
