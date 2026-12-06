[Econometrics: records](../README.md) / [`exercises_ch08`](README.md)

### Exercise 8.3

**Depends on:** Definition (8.2 constrained least squares)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.3** In the model $Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e$, with $\beta _ {1}$ and $\beta _ {2}$ each $k \times 1$, find the CLS estimator of $\beta=\left(\beta _ {1}, \beta _ {2}\right)$ subject to the constraint that $\beta _ {1}=-\beta _ {2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Reading $\beta = (\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime} \in ℝ^{2k}$, uniqueness of the CLS estimator requires $\ker(𝑿) \cap \lbrace(\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime} \in ℝ^{2k} : \beta _ {1} + \beta _ {2} = 0\rbrace = \lbrace0\rbrace$ (with $n \ge k$), for which full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = 2k$ ($n \ge 2k$) of the stacked design $𝑿 = [𝑿 _ {1}, 𝑿 _ {2}]$ is sufficient (and required if invoking the general formula (8.8)).

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1130-1130; manuscript p. 218.
