[Probability and Statistics: records](../README.md) / [`exercises_ch16`](README.md)

### Exercise 16.2

**Depends on:** Result (16.8 beta posterior for Bernoulli sampling)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.2** Let $p$ be the probability of your textbook author Bruce making a free throw shot.

(a) Consider the prior $\pi(p)=\mathop{\mathrm{beta}}\nolimits(1,1)$. (Beta with $\alpha=1$ and $\beta=1$.) Write and sketch the prior density. Does this prior seem to you to be a good choice for representing uncertainty about $p$?

(b) Bruce attempts one free throw shot and misses. Write the likelihood and posterior densities. Find the posterior mean $\widehat{p} _ {\text {Bayes }}$ and the MLE $\widehat{p} _ {\text {mle }}$.

(c) Bruce attempts a second free throw shot and misses. Find the posterior density and mean given the two shots. Find the MLE.

(d) Bruce attempts a third free throw shot and makes the basket. Find the estimators $\widehat{p} _ {\text {Bayes }}$ and $\widehat{p} _ {\text {mle }}$.

(e) Compare the sequence of estimators. In this context is the Bayes or MLE more sensible?

**Note (addendum).** Mathematical completion (problem hypotheses): Model the free throw outcomes in parts (b) to (d) as conditionally i.i.d. $\mathop{\mathrm{Bernoulli}}\nolimits(p)$ draws (${1}$ for a made shot, ${0}$ for a miss) given $p$, taking the closed parameter space $p \in [0, 1]$ (with $0^{0} := 1$ in the likelihood) so that the boundary maximum likelihood estimators in parts (b) and (c) exist.

**Note.** Section 16.14 Exercises. Source passage: Ch_16/Ch_16.md, lines 714-724; manuscript p. 334.
