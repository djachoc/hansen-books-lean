<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch16.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 7 entries (7 Exercise); 7 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 16.1

**Depends on:** Definition (16.7 proportionality to a density)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.1** Show equation (16.1). This is the same as showing that

$$
\sqrt{\nu_{1} v_{2}} \phi\left(\nu_{1}\left(x-\mu_{1}\right)\right) \phi\left(\nu_{2}\left(x-\mu_{2}\right)\right)=c \sqrt{\bar{\nu}} \phi(\bar{\nu}(x-\bar{\mu}))
$$

where $c$ can depend on the parameters but not $x$.

**Referenced equations:**

$$
\begin{aligned}
\mathrm{N}\left(\mu_{1}, 1 / \nu_{1}\right) \times \mathrm{N}\left(\mu_{2}, 1 / \nu_{2}\right)
& \propto \mathrm{N}(\bar{\mu}, 1 / \bar{\nu}) \\
\bar{\mu}
& =\frac{\nu_{1} \mu_{1}+\nu_{2} \mu_{2}}{\nu_{1}+\nu_{2}} \\
\bar{\nu} & =\nu_{1}+\nu_{2} .
\end{aligned}
\tag{16.1}
$$

**Note (printed slip).** The first radical contains a Latin $v_2$ for the second precision, denoted by the Greek $\nu_2$ in (16.1) and inside the second density.

**Note (addendum).** The exercise uses the precisions themselves inside the standard-normal densities. Under (16.1) the standardized arguments require the square roots of the precisions, so the displayed identity as printed is generally false for a constant independent of $x$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mu_{1}, \mu_{2} \in \mathbb{R}$ and strictly positive precisions $\nu_{1} > 0, \nu_{2} > 0$ (so $\bar{\nu} = \nu_{1} + \nu_{2} > 0$, $\bar{\mu}$ avoids division by zero, and the $\mathrm{N}(\mu_{i}, 1/\nu_{i})$ Lebesgue densities $\sqrt{\nu_{i}}\phi(\sqrt{\nu_{i}}(x - \mu_{i}))$ are well-defined for all $x \in \mathbb{R}$, with $c > 0$ independent of $x$).

**Note.** Asks for a proof of the normal product formula in (16.1), where $\bar{\mu}=(\nu_1\mu_1+\nu_2\mu_2)/(\nu_1+\nu_2)$, $\bar{\nu}=\nu_1+\nu_2$, and $\phi$ denotes the standard normal density. Section 16.14 Exercises. Source passage: Ch_16/Ch_16.md, lines 706-712; manuscript p. 334.

---

### Exercise 16.2

**Depends on:** Result (16.8 beta posterior for Bernoulli sampling)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.2** Let $p$ be the probability of your textbook author Bruce making a free throw shot.

(a) Consider the prior $\pi(p)=\operatorname{beta}(1,1)$. (Beta with $\alpha=1$ and $\beta=1$.) Write and sketch the prior density. Does this prior seem to you to be a good choice for representing uncertainty about $p$?

(b) Bruce attempts one free throw shot and misses. Write the likelihood and posterior densities. Find the posterior mean $\widehat{p}_{\text {Bayes }}$ and the MLE $\widehat{p}_{\text {mle }}$.

(c) Bruce attempts a second free throw shot and misses. Find the posterior density and mean given the two shots. Find the MLE.

(d) Bruce attempts a third free throw shot and makes the basket. Find the estimators $\widehat{p}_{\text {Bayes }}$ and $\widehat{p}_{\text {mle }}$.

(e) Compare the sequence of estimators. In this context is the Bayes or MLE more sensible?

**Note (addendum).** Mathematical completion (problem hypotheses): Model the free throw outcomes in parts (b) to (d) as conditionally i.i.d. $\operatorname{Bernoulli}(p)$ draws ($1$ for a made shot, $0$ for a miss) given $p$, taking the closed parameter space $p \in [0, 1]$ (with $0^{0} := 1$ in the likelihood) so that the boundary maximum likelihood estimators in parts (b) and (c) exist.

**Note.** Section 16.14 Exercises. Source passage: Ch_16/Ch_16.md, lines 714-724; manuscript p. 334.

---

### Exercise 16.3

**Depends on:** Definition (16.7 conjugate prior), Definition (16.3 posterior density), Definition (16.4 Bayes estimator and posterior mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.3** Take the exponential density $f(x \mid \lambda)=\frac{1}{\lambda} \exp \left(-\frac{x}{\lambda}\right)$ for $\lambda>0$.

(a) Find the conjugate prior $\pi(\lambda)$.

(b) Find the posterior $\pi(\lambda \mid X)$ given a random sample.

(c) Find the posterior mean $\widehat{\lambda}_{\text {Bayes }}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Restrict the exponential density to support $x \ge 0$ (setting $f(x \mid \lambda) = 0$ for $x < 0$), assume $X = (X_{1}, \dots, X_{n})$ is an i.i.d. random sample of size $n \ge 1$ (so $\sum_{i=1}^{n} X_{i} > 0$ almost surely), and interpret "the conjugate prior" as the standard two-parameter natural conjugate family on $\Theta = (0, \infty)$ with strictly positive hyperparameters so that $\pi(\lambda)$ is a proper Lebesgue density.

**Note.** Section 16.14 Exercises. Source passage: Ch_16/Ch_16.md, lines 726-732; manuscript p. 334.

---

### Exercise 16.4

**Depends on:** Definition (16.7 conjugate prior), Definition (16.3 posterior density), Definition (16.4 Bayes estimator and posterior mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.4** Take the Poisson density $f(x \mid \lambda)=\frac{e^{-\lambda} \lambda^{x}}{x!}$ for $\lambda>0$.

(a) Find the conjugate prior $\pi(\lambda)$.

(b) Find the posterior $\pi(\lambda \mid X)$ given a random sample.

(c) Find the posterior mean $\widehat{\lambda}_{\text {Bayes }}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Specify the discrete support $x \in \mathbb{Z}_{\ge 0} = \{0, 1, 2, \dots\}$ with respect to counting measure (so $f(x \mid \lambda)$ is a probability mass function), assume $X = (X_{1}, \dots, X_{n}) \in \mathbb{Z}_{\ge 0}^{n}$ is an i.i.d. sample of size $n \ge 1$, and interpret "the conjugate prior" as the standard two-parameter natural conjugate family on $\Theta = (0, \infty)$ with strictly positive hyperparameters ensuring $\int_{0}^{\infty} \pi(\lambda)\,d\lambda = 1$.

**Note.** Section 16.14 Exercises. Source passage: Ch_16/Ch_16.md, lines 734-740; manuscript p. 334.

---

### Exercise 16.5

**Depends on:** Definition (16.7 conjugate prior), Definition (16.3 posterior density), Definition (16.4 Bayes estimator and posterior mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.5** Take the Poisson density $f(x \mid \lambda)=\frac{e^{-\lambda} \lambda^{x}}{x!}$ for $\lambda>0$.

(a) Find the conjugate prior $\pi(\lambda)$.

(b) Find the posterior $\pi(\lambda \mid X)$ given a random sample.

(c) Find the posterior mean $\widehat{\lambda}_{\text {Bayes }}$.

**Note (printed slip).** The Poisson density and all three tasks repeat Exercise 16.4 under a distinct printed label.

**Note (addendum).** Mathematical completion (problem hypotheses): As in `Exercise 16.4`, specify discrete support $x \in \mathbb{Z}_{\ge 0}$ under counting measure, an i.i.d. sample $X = (X_{1}, \dots, X_{n}) \in \mathbb{Z}_{\ge 0}^{n}$ of size $n \ge 1$, and strictly positive hyperparameters for the two-parameter natural conjugate family on $\Theta = (0, \infty)$.

**Note.** Section 16.14 Exercises. Source passage: Ch_16/Ch_16.md, lines 742-748; manuscript p. 334-335.

---

### Exercise 16.6

**Depends on:** Definition (16.7 conjugate prior), Definition (16.3 posterior density), Definition (16.4 Bayes estimator and posterior mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.6** Take the Pareto density $f(x \mid \alpha)=\frac{\alpha}{x^{\alpha+1}}$ for $x>1$ and $\alpha>0$.

(a) Find the conjugate prior $\pi(\alpha)$. (This may be tricky.)

(b) Find the posterior $\pi(\alpha \mid X)$ given a random sample.

(c) Find the posterior mean $\widehat{\alpha}_{\text {Bayes }}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Set $f(x \mid \alpha) = 0$ for $x \le 1$, assume $X = (X_{1}, \dots, X_{n})$ is an i.i.d. random sample of size $n \ge 1$ (so every $X_{i} > 1$ and $\sum_{i=1}^{n} \log X_{i} > 0$ almost surely), and interpret "the conjugate prior" as the standard two-parameter natural conjugate family on $\Theta = (0, \infty)$ with strictly positive hyperparameters.

**Note.** Section 16.14 Exercises. Source passage: Ch_16/Ch_16.md, lines 750-756; manuscript p. 335.

---

### Exercise 16.7

**Depends on:** Definition (16.7 conjugate prior), Definition (16.3 posterior density), Definition (16.4 Bayes estimator and posterior mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.7** Take the $U[0, \theta]$ density $f(x \mid \theta)=1 / \theta$ for $0 \leq x \leq \theta$.

(a) Find the conjugate prior $\pi(\theta)$. (This may be tricky.)

(b) Find the posterior $\pi(\theta \mid X)$ given a random sample.

(c) Find the posterior mean $\widehat{\theta}_{\text {Bayes }}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Restrict the parameter space to $\theta > 0$, write the density on $\mathbb{R}$ explicitly with its $\theta$-dependent support indicator $f(x \mid \theta) = \theta^{-1}\mathbb{1}_{[0, \theta]}(x)$, assume $X = (X_{1}, \dots, X_{n})$ is an i.i.d. random sample of size $n \ge 1$, and take strictly positive hyperparameters for the two-parameter natural conjugate family on $\Theta = (0, \infty)$ so $\int_{0}^{\infty} \pi(\theta)\,d\theta = 1$ (note that for $n = 1$ the likelihood alone is not integrable in $\theta$, whereas its product with any proper prior in the conjugate family yields a proper posterior with finite mean for every $n \ge 1$).

**Note.** Section 16.14 Exercises. Source passage: Ch_16/Ch_16.md, lines 758-764; manuscript p. 335.
