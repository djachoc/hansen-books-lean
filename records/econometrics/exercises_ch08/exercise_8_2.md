[Econometrics: records](../README.md) / [`exercises_ch08`](README.md)

### Exercise 8.2

**Depends on:** Definition (8.2 constrained least squares)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.2** In the model $Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e$, show directly from definition (8.3) that the CLS estimator of $\beta=\left(\beta _ {1}, \beta _ {2}\right)$ subject to the constraint $\beta _ {1}=𝒄$ (where $𝒄$ is some given vector) is OLS of $Y-X _ {1}^{\prime} 𝒄$ on $X _ {2}$.

**Referenced equations:**

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (8.3)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\beta = (\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1}+k _ {2}}$, $𝒄 \in ℝ^{k _ {1}}$, $n \ge k _ {2}$, and that the unrestricted regressor block $𝑿 _ {2} = (X _ {21}, \dots, X _ {2n})^{\prime} \in ℝ^{n \times k _ {2}}$ has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {2}) = k _ {2}$ ($\sum _ {i=1}^{n}X _ {2i}X _ {2i}^{\prime} \gt 0$) so both the CLS minimizer and the stated OLS estimator are uniquely defined.

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1128-1128; manuscript p. 218.
