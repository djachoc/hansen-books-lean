<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch11.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 11 entries (11 Exercise); 11 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 11.1

**Depends on:** Result (11.4 smooth function inference)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.1** The coefficient of variation of $X$ is $\mathrm{cv}=100 \times \sigma / \mu$ where $\sigma^{2}=\mathop{\mathrm{var}}\nolimits[X]$ and $\mu=𝔼[X]$.

(a) Propose a plug-in moment estimator $\widehat{\mathrm{cv}}$ for cv .

(b) Find the variance of the asymptotic distribution of $\sqrt{n}(\widehat{\mathrm{cv}}-\mathrm{cv})$.

(c) Propose an estimator of the asymptotic variance of $\widehat{\mathrm{cv}}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. scalar random variables with $n \ge 2$. Well-posedness of $\mathrm{cv}$ requires $𝔼[X^{2}] \lt \infty$ and $\mu = 𝔼[X] \ne 0$ (with $\widehat{\mathrm{cv}}$ defined in finite samples on $\lbrace\bar{X} _ {n} \ne 0\rbrace$, which has probability tending to ${1}$), while parts (b) and (c) via `Result (11.4 smooth function inference)` additionally require $𝔼[X^{4}] \lt \infty$ and $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[X] \gt 0$ (since $v \mapsto \sqrt{v}$ is not differentiable at $v = 0$).

**Note.** Section 11.16 Exercises. Source passage: Ch_11/Ch_11.md, lines 1137-1143; manuscript p. 246.

---

### Exercise 11.2

**Depends on:** Definition (11.5 central moments and sample analogs), Result (11.5 central moment variance), Result (11.4 smooth function inference)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.2** The skewness of a random variable is

$$
    \text { skew }=\frac{\mu _ {3}}{\sigma^{3}}
$$

where $\mu _ {3}$ is the third central moment.

(a) Propose a plug-in moment estimator $\widehat{\text { skew }}$ for skew.

(b) Find the variance of the asymptotic distribution of $\sqrt{n}\left(\widehat{\text { skew }}-\text{skew}\right)$.

(c) Propose an estimator of the asymptotic variance of $\widehat{\text { skew }}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. scalar random variables with $n \ge 2$. Well-posedness of population skewness requires $𝔼\vert X\vert^{3} \lt \infty$ and $\sigma = \sqrt{\mathop{\mathrm{var}}\nolimits[X]} \gt 0$ (with the sample estimator defined on $\lbrace\widehat{\sigma} \gt 0\rbrace$), while parts (b) and (c) via `Result (11.4 smooth function inference)` require $𝔼[X^{6}] \lt \infty$ and $\sigma^{2} \gt 0$.

**Note.** Section 11.16 Exercises. Source passage: Ch_11/Ch_11.md, lines 1145-1157; manuscript p. 246-247.

---

### Exercise 11.3

**Depends on:** Result (11.2 multivariate sample mean inference)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.3** A Bernoulli random variable $X$ is

$$
    \begin{aligned}
    & ℙ[X=0]=1-p \cr
    & ℙ[X=1]=p .
    \end{aligned}
$$

(a) Propose a moment estimator $\widehat{p}$ for $p$.

(b) Find the variance of the asymptotic distribution of $\sqrt{n}(\widehat{p}-p)$.

(c) Use the knowledge of the Bernoulli distribution to simplify the asymptotic variance.

(d) Propose an estimator of the asymptotic variance of $\widehat{p}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. $\mathop{\mathrm{Bernoulli}}\nolimits(p)$ observations (`Definition (3.2 Bernoulli distribution)`), with $p \in (0, 1)$ for a nondegenerate normal limit in part (b) and $n \ge 2$ if using the $(n-1)^{-1}$-normalized sample variance in part (d).

**Note.** Section 11.16 Exercises. Source passage: Ch_11/Ch_11.md, lines 1159-1174; manuscript p. 247.

---

### Exercise 11.4

**Depends on:** Procedure (11.7 parametric method of moments)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.4** Propose a moment estimator $\widehat{\lambda}$ for the parameter $\lambda$ of a Poisson distribution (Section 3.6).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) are i.i.d. draws from the $\mathop{\mathrm{Poisson}}\nolimits(\lambda)$ distribution of `Definition (3.6 Poisson distribution)` with $\lambda \in (0, \infty)$; note that in finite samples the all-zero event $\lbrace X _ {1} = \dots = X _ {n} = 0\rbrace$ occurs with positive probability $e^{-n\lambda} \gt 0$ (tending to ${0}$ as $n \to \infty$), placing a sample-moment estimate on the boundary ${\lbrace0\rbrace}$ of $(0, \infty)$.

**Note.** Section 3.6 defines the Poisson parameterization used in the question. Section 11.16 Exercises. Source passage: Ch_11/Ch_11.md, lines 1176-1176; manuscript p. 247.

---

### Exercise 11.5

**Depends on:** Procedure (11.7 parametric method of moments)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.5** Propose a moment estimator $(\widehat{p}, \widehat{r})$ for the parameters $(p, r)$ of the Negative Binomial distribution (Section 3.7).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ ($n \ge 2$) are i.i.d. draws from the Negative Binomial distribution of `Definition (3.7 negative binomial distribution)` with $(p, r) \in (0, 1) \times (0, \infty)$; note that in finite samples an admissible moment solution in $(0, 1) \times (0, \infty)$ exists on the event where the sample mean is strictly positive and strictly smaller than the sample variance (an event of probability tending to ${1}$ as $n \to \infty$).

**Note.** Section 3.7 defines the negative binomial parameterization used in the question. Section 11.16 Exercises. Source passage: Ch_11/Ch_11.md, lines 1178-1178; manuscript p. 247.

---

### Exercise 11.6

**Depends on:** Result (11.2 multivariate sample mean inference)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.6** You travel to the planet *Estimation* as part of an economics expedition. Families are organized as pairs of individuals identified as *alphas* and *betas*. You are interested in their wage distributions. Let $X _ {a}, X _ {b}$ denote the wages of a family pair. Let $\mu _ {a}, \mu _ {b}, \sigma _ {a}^{2}, \sigma _ {b}^{2}$ and $\sigma _ {a b}$ denote the means, variances, and covariance of the alpha and beta wages within a family. You gather a random sample of $n$ families and obtain the data set $\left\lbrace\left(X _ {a 1}, X _ {b 1}\right),\left(X _ {a 2}, X _ {b 2}\right), \ldots,\left(X _ {a n}, X _ {b n}\right)\right\rbrace$. We assume that the family pairs $\left(X _ {a i}, X _ {b i}\right)$ are mutually independent and identically distributed across $i$.

(a) Write down an estimator $\widehat{\theta}$ for $\theta=\mu _ {b}-\mu _ {a}$, the wage difference between betas and alphas.

(b) Find $\mathop{\mathrm{var}}\nolimits\left[X _ {b}-X _ {a}\right]$. Write it in terms of the parameters given above.

(c) Find the asymptotic distribution for $\sqrt{n}(\widehat{\theta}-\theta)$ as $n \rightarrow \infty$. Write it in terms of the parameters given above.

(d) Construct an estimator of the asymptotic variance. Be explicit.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼[X _ {a}^{2}] \lt \infty$ and $𝔼[X _ {b}^{2}] \lt \infty$ (so $\sigma _ {a}^{2}, \sigma _ {b}^{2}, \sigma _ {ab}$ exist and are finite), $n \ge 2$ for variance estimation in part (d), and $\mathop{\mathrm{var}}\nolimits[X _ {b} - X _ {a}] \gt 0$ for a nondegenerate normal limit in part (c).

**Note.** Section 11.16 Exercises. Source passage: Ch_11/Ch_11.md, lines 1180-1188; manuscript p. 247.

---

### Exercise 11.7

**Depends on:** Definition (11.12 empirical distribution function)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.7** You want to estimate the percentage of a population which has a wage below &#8203;\$15 an hour. You consider three approaches.

(a) Estimate a normal distribution by MLE. Use the percentage of the fitted normal distribution below &#8203;\$15.

(b) Estimate a log-normal distribution by MLE. Use the percentage of the fitted normal distribution below &#8203;\$15.

(c) Estimate the empirical distribution function at &#8203;\$15. Use the EDF estimate.

Which method do you advocate. Why?

**Note (printed slip).** Part (b) prints “Use the percentage of the fitted normal distribution below &#8203;\$15” after fitting a log-normal model; read “fitted log-normal distribution”.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. wage sample $X _ {1}, \dots, X _ {n}$ ($n \ge 2$ with non-constant observations for the normal and log-normal variance MLEs), and $X _ {i} \gt 0$ for all $i$ in part (b) so $\log X _ {i}$ is defined.

**Note.** Section 11.16 Exercises. Source passage: Ch_11/Ch_11.md, lines 1190-1198; manuscript p. 247.

---

### Exercise 11.8

**Depends on:** Example (11.8 exponential), Result (11.4 smooth function inference)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.8** You believe $X$ is distributed exponentially and want to estimate $\theta=ℙ[X\gt5]$. You have the estimate $\bar{X} _ {n}=4.3$ with standard error $s\left(\bar{X} _ {n}\right)=1$. Find an estimate of $\theta$ and a standard error of estimation.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. draws from $\mathop{\mathrm{Exponential}}\nolimits(\lambda)$ (`Definition (3.9 exponential distribution)` and `Example (11.8 exponential)`) with ${\lambda \gt 0}$ (so $\bar{X} _ {n} \gt 0$ holds almost surely for all $n \ge 1$ and at the reported $\bar{X} _ {n} = 4.3$, and $s(\bar{X} _ {n}) = \sqrt{n^{-1}\widehat{V} _ {\bar{X}}}$ already incorporates the $n^{-1/2}$ factor needed in `Result (11.4 smooth function inference)` without requiring $n$ separately).

**Note.** Section 11.16 Exercises. Source passage: Ch_11/Ch_11.md, lines 1200-1200; manuscript p. 247.

---

### Exercise 11.9

**Depends on:** Definition (11.12 empirical distribution function), Theorem 11.5, Result (11.4 smooth function inference)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.9** You believe $X$ is distributed Pareto $(\alpha, 1)$. You want to estimate $\alpha$.

(a) Use the Pareto model to calculate $ℙ[X \leq x]$.

(b) You are given the EDF estimate $F _ {n}(5)=0.9$ from a sample of size $n=100$. (That is, $F _ {n}(x)=0.9$ for $x=5$.) Calculate a standard error for this estimate.

(c) Use the above information to form an estimator for $\alpha$. Find $\widehat{\alpha}$ and a standard error for $\widehat{\alpha}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ ($n = 100$) are i.i.d. draws from $\mathop{\mathrm{Pareto}}\nolimits(\alpha, 1)$ (`Definition (3.21 Pareto distribution)`) with ${\alpha \gt 0}$; in general finite samples, inverting $F _ {n}(5)$ in part (c) requires the event $0 \lt F _ {n}(5) \lt 1$ (which holds at the reported $F _ {n}(5) = 0.9$ and occurs with probability tending to ${1}$ as $n \to \infty$).

**Note.** Section 3.21 gives the Pareto distribution and its parameterization. Section 11.16 Exercises. Source passage: Ch_11/Ch_11.md, lines 1202-1208; manuscript p. 248.

---

### Exercise 11.10

**Depends on:** Theorem 11.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.10** Use Theorem 11.9 to find the asymptotic distribution of the sample median.

(a) Find the asymptotic distribution for general density $f(x)$.

(b) Find the asymptotic distribution when $f(x) \sim \mathrm{N}\left(\mu, \sigma^{2}\right)$.

(c) Find the asymptotic distribution when $f(x)$ is double exponential. Write your answer in terms of the variance $\sigma^{2}$ of $X$.

(d) Compare the answers from (b) and (c). In which case is the variance of the asymptotic distribution smaller? Do you have an intuitive explanation?

**Note (printed slip).** Part (b) prints “when f(x) ∼ N(μ, σ²)”; read “when X ∼ N(μ, σ²)” (or “when f(x) is the N(μ, σ²) density”).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. Throughout part (a), assume the CDF $F$ is differentiable at the population median $q(0.5)$ with $f(q(0.5)) = F^{\prime}(q(0.5)) \gt 0$ (for instance, $f$ is continuous at $q(0.5)$ with $f(q(0.5)) \gt 0$). In parts (b) and (c), assume $\sigma^{2} \gt 0$; note that for the double exponential (Laplace) distribution (`Definition (3.10 double exponential distribution)`, possibly shifted by $\mu$), although $f$ has a non-differentiable kink at the median, $f$ is continuous and strictly positive there, so $F$ is differentiable at $q(0.5)$ and Theorem 11.9 applies.

**Note.** Section 11.16 Exercises. Source passage: Ch_11/Ch_11.md, lines 1210-1218; manuscript p. 248.

---

### Exercise 11.11

**Depends on:** Definition (11.12 empirical distribution function)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.11** Prove Theorem 11.5.

**Note (addendum).** Mathematical completion (problem hypotheses): To hold for arbitrary $x \in ℝ^{m}$ as stated in Theorem 11.5, interpret $\mathrm{N}(0, 0)$ at boundary points where $F(x) \in \lbrace0, 1\rbrace$ as the degenerate point-mass distribution at ${0}$ (or restrict to $x \in ℝ^{m}$ satisfying $0 \lt F(x) \lt 1$).

**Note.** Asks for a proof of Theorem 11.5. Section 11.16 Exercises. Source passage: Ch_11/Ch_11.md, lines 1220-1220; manuscript p. 248.
