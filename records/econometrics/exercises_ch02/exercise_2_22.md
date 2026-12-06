[Econometrics: records](../README.md) / [`exercises_ch02`](README.md)

### Exercise 2.22

**Depends on:** Definition 2.3, Definition 2.4, Result (2.24 omitted variable bias)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.22** Take the homoskedastic model

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e \cr
    𝔼\left[e \mid X _ {1}, X _ {2}\right] & =0 \cr
    𝔼\left[e^{2} \mid X _ {1}, X _ {2}\right] & =\sigma^{2} \cr
    𝔼\left[X _ {2} \mid X _ {1}\right] & =\Gamma X _ {1} .
    \end{aligned}
$$

Assume ${\Gamma \neq 0}$. Suppose the parameter $\beta _ {1}$ is of interest. We know that the exclusion of $X _ {2}$ creates omited variable bias in the projection coefficient on $X _ {2}$. It also changes the equation error. Our question is: what is the effect on the homoskedasticity property of the induced equation error? Does the exclusion of $X _ {2}$ induce heteroskedasticity or not? Be specific.

**Note (printed slip).** The exercise says the exclusion of X₂ “creates omited variable bias in the projection coefficient on X₂”. With X₂ excluded, the coefficient that remains and carries the bias is the one on X₁ (the parameter of interest β₁); read “on X₁”.

**Note (addendum).** Mathematical completion (problem hypotheses): Complementing the printed-slip note ("coefficient on $X _ {1}$"), well-posedness of the short linear projection of $Y$ on $X _ {1}$ and of the conditional second moment of the induced short-regression error given $X _ {1}$ requires $𝔼\Vert X _ {1}\Vert^{2} \lt \infty$, $𝔼\Vert X _ {2}\Vert^{2} \lt \infty$ (which together with $𝔼[e^{2} \mid X _ {1}, X _ {2}] = \sigma^{2} \lt \infty$ imply $𝔼[Y^{2}] \lt \infty$), and $𝔼[X _ {1}X _ {1}^{\prime}] \gt 0$.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2140-2151; manuscript p. 60.
