[Probability and Statistics: records](../README.md) / [`exercises_ch16`](README.md)

### Exercise 16.4

**Depends on:** Definition (16.7 conjugate prior), Definition (16.3 posterior density), Definition (16.4 Bayes estimator and posterior mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.4** Take the Poisson density $f(x \mid \lambda)=\frac{e^{-\lambda} \lambda^{x}}{x!}$ for ${\lambda\gt0}$.

(a) Find the conjugate prior $\pi(\lambda)$.

(b) Find the posterior $\pi(\lambda \mid X)$ given a random sample.

(c) Find the posterior mean $\widehat{\lambda} _ {\text {Bayes }}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Specify the discrete support $x \in ℤ _ {\ge 0} = \lbrace0, 1, 2, \dots\rbrace$ with respect to counting measure (so $f(x \mid \lambda)$ is a probability mass function), assume $X = (X _ {1}, \dots, X _ {n}) \in ℤ _ {\ge 0}^{n}$ is an i.i.d. sample of size $n \ge 1$, and interpret "the conjugate prior" as the standard two-parameter natural conjugate family on $\Theta = (0, \infty)$ with strictly positive hyperparameters ensuring $\int _ {0}^{\infty} \pi(\lambda)\thinspace d\lambda = 1$.

**Note.** Section 16.14 Exercises. Source passage: Ch_16/Ch_16.md, lines 734-740; manuscript p. 334.
