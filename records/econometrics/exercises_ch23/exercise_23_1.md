[Econometrics: records](../README.md) / [`exercises_ch23`](README.md)

### Exercise 23.1

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.3 nonlinear least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.1** Take the model $Y=\exp (\theta)+e$ with $𝔼[e]=0$.

(a) Is the CEF linear or nonlinear in $\theta$ ? Is this a nonlinear regression model?
(b) Is there a way to estimate the model using linear methods? If so, explain how to obtain an estimator $\widehat{\theta}$ for $\theta$.
(c) Is your answer in part (b) the same as the NLLS estimator, or different?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}) _ {i=1}^{n}$ is an i.i.d. sample with $𝔼[Y^{2}] \lt \infty$ and $\theta \in \Theta \subseteq ℝ$; because $\exp(\theta) \gt 0$ for all $\theta \in ℝ$, finite-sample attainment of an unconstrained parameter estimate on $\Theta = ℝ$ in parts (b)–(c) requires restricting to sample realizations on which the unrestricted mean target is strictly positive (an event whose probability approaches ${1}$ as $n \to \infty$ since $𝔼[Y] = \exp(\theta _ {0}) \gt 0$), or taking $\Theta = [\underline{\theta}, \overline{\theta}]$ compact with $\theta _ {0} \in \Theta$.

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 528-532; manuscript p. 787.
