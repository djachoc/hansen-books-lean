[Econometrics: records](../README.md) / [`exercises_ch28`](README.md)

### Exercise 28.9

**Depends on:** Definition (28.2 weighted mean-squared error), Definition (28.26 model averaging estimator and equal weighting)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.9** Suppose you have two unbiased estimators $\widehat{\theta} _ {1}$ and $\widehat{\theta} _ {2}$ of a parameter vector $\widehat{\theta}$ with covariance matrices $𝑽 _ {1}$ and $𝑽 _ {2}$. Take the goal of minimizing the unweighted mean squared error, e.g. $\mathop{\mathrm{tr}}\nolimits 𝑽 _ {1}$ for $\widehat{\theta} _ {1}$. Assume that $\widehat{\theta} _ {1}$ and $\widehat{\theta} _ {2}$ are uncorrelated.

(a) Show that the optimal weighted average estimator equals

$$
    \frac{\frac{1}{\mathop{\mathrm{tr}}\nolimits 𝑽 _ {1}} \widehat{\theta} _ {1}+\frac{1}{\mathop{\mathrm{tr}}\nolimits 𝑽 _ {2}} \widehat{\theta} _ {2}}{\frac{1}{\mathop{\mathrm{tr}}\nolimits 𝑽 _ {1}}+\frac{1}{\mathop{\mathrm{tr}}\nolimits 𝑽 _ {2}}} .
$$

(b) Generalize to the case of $M$ unbiased uncorrelated estimators.
(c) Interpret the formulae.

**Referenced equations:**

$$
    \widehat{\theta}(w)=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} . \qquad (28.29)
$$

**Note (printed slip).** The opening sentence prints 'unbiased estimators $\widehat{\theta} _ 1$ and $\widehat{\theta} _ 2$ of a parameter vector $\widehat{\theta}$'; read 'of a parameter vector $\theta$'.

**Note (addendum).** Mathematical completion (problem hypotheses): Complementing the printed-slip note ($\theta$ for $\widehat{\theta}$), assume $𝔼\Vert\widehat{\theta} _ {m}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta} _ {m}] = \theta$, $\mathop{\mathrm{cov}}\nolimits(\widehat{\theta} _ {m}, \widehat{\theta} _ {\ell}) = 0$ for all $m \ne \ell$, *strict positivity* $\mathop{\mathrm{tr}}\nolimits(𝑽 _ {m}) \gt 0$ for all $m = 1, \dots, M$ (so $1/\mathop{\mathrm{tr}}\nolimits(𝑽 _ {m})$ is finite), and that minimization is performed over deterministic weights $w = (w _ {1}, \dots, w _ {M})^{\prime}$ subject to the affine unbiasedness constraint $\sum _ {m=1}^{M}w _ {m} = 1$ (without $\sum _ {m=1}^{M}w _ {m} = 1$, minimizing unweighted MSE depends on $\Vert\theta\Vert^{2}$ via shrinkage toward zero as in `Theorem 28.11`).

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1961-1968; manuscript p. 920.
