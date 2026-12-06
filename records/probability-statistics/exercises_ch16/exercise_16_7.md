[Probability and Statistics: records](../README.md) / [`exercises_ch16`](README.md)

### Exercise 16.7

**Depends on:** Definition (16.7 conjugate prior), Definition (16.3 posterior density), Definition (16.4 Bayes estimator and posterior mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.7** Take the $U[0, \theta]$ density $f(x \mid \theta)=1 / \theta$ for $0 \leq x \leq \theta$.

(a) Find the conjugate prior $\pi(\theta)$. (This may be tricky.)

(b) Find the posterior $\pi(\theta \mid X)$ given a random sample.

(c) Find the posterior mean $\widehat{\theta} _ {\text {Bayes }}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Restrict the parameter space to ${\theta \gt 0}$, write the density on $ℝ$ explicitly with its $\theta$-dependent support indicator $f(x \mid \theta) = \theta^{-1}\mathbb{1} _ {[0, \theta]}(x)$, assume $X = (X _ {1}, \dots, X _ {n})$ is an i.i.d. random sample of size $n \ge 1$, and take strictly positive hyperparameters for the two-parameter natural conjugate family on $\Theta = (0, \infty)$ so $\int _ {0}^{\infty} \pi(\theta)\thinspace d\theta = 1$ (note that for $n = 1$ the likelihood alone is not integrable in $\theta$, whereas its product with any proper prior in the conjugate family yields a proper posterior with finite mean for every $n \ge 1$).

**Note.** Section 16.14 Exercises. Source passage: Ch_16/Ch_16.md, lines 758-764; manuscript p. 335.
