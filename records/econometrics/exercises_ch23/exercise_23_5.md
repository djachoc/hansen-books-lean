[Econometrics: records](../README.md) / [`exercises_ch23`](README.md)

### Exercise 23.5

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.3 nonlinear least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.5** Take the model $Y=m(X, \theta)+e$ with $e \mid X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$. Find the MLE for $\theta$ and $\sigma^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. (or condition on $(X _ {1}, \dots, X _ {n})$ with the marginal distribution of $X _ {i}$ ancillary for $(\theta, \sigma^{2}){}$), $(\theta, \sigma^{2}) \in \Theta \times (0, \infty)$ with $\Theta$ nonempty compact and $\theta \mapsto m(X _ {i}, \theta)$ continuous so a maximizer in $\theta$ exists, and $ℙ[\exists \theta \in \Theta : Y _ {i} = m(X _ {i}, \theta) \text{ for all } i = 1, \dots, n] = 0$ (preventing a zero-residual fit along which the Gaussian log-likelihood diverges to $+\infty$ as $\sigma^{2} \downarrow 0$).

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 548-548; manuscript p. 788.
