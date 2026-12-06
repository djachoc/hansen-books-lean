[Econometrics: records](../README.md) / [`exercises_ch23`](README.md)

### Exercise 23.4

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.2 correct specification and point identification), Definition (23.3 nonlinear least squares estimator), Definition (23.5 NLLS covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.4** Take the model $Y=\beta _ {1} \exp \left(\beta _ {2} X\right)+e$ with $𝔼[e \mid X]=0$.

(a) Are the parameters $\left(\beta _ {1}, \beta _ {2}\right)$ identified?
(b) Find an expression to calculate the covariance matrix of the NLLS estimatiors $\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. and $X$ takes at least two distinct values with positive probability; in part (b), assume the true parameter $\theta _ {0} = (\beta _ {1,0}, \beta _ {2,0})$ lies in the interior of a compact set $\Theta \subset ℝ^{2}$ within the identified region where $𝑸 = 𝔼[m _ {\theta i}m _ {\theta i}^{\prime}] \gt 0$, $𝔼[Y^{4}] \lt \infty$, and $𝔼[\sup _ {\theta \in 𝒩}(1 + X^{4})\exp(4\beta _ {2}X)] \lt \infty$ on a neighborhood $𝒩$ of $\theta _ {0}$ so `Assumption 23.2` and `Theorem 23.2` apply.

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 543-546; manuscript p. 788.
