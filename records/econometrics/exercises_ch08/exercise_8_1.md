[Econometrics: records](../README.md) / [`exercises_ch08`](README.md)

### Exercise 8.1

**Depends on:** Definition (8.2 constrained least squares)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.1** In the model $Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e$, show directly from definition (8.3) that the CLS estimator of $\beta=\left(\beta _ {1}, \beta _ {2}\right)$ subject to the constraint that $\beta _ {2}=0$ is the OLS regression of $Y$ on $X _ {1}$.

**Referenced equations:**

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (8.3)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): For the constrained minimizer in (8.3) and the OLS regression of $Y$ on $X _ {1}$ to be uniquely defined, assume $n \ge k _ {1}$ and that the retained sample regressor matrix $𝑿 _ {1} = (X _ {11}, \dots, X _ {1n})^{\prime} \in ℝ^{n \times k _ {1}}$ has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1}) = k _ {1}$ ($\sum _ {i=1}^{n}X _ {1i}X _ {1i}^{\prime} \gt 0$), reading $\beta = (\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime}$ as stacked column subvectors.

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1126-1126; manuscript p. 218.
