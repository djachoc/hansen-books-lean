<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch06.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 17 entries (17 Exercise); 17 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 6.1

**Depends on:** Definition (6.23 exercise sampling notation)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.1** Suppose that another observation $X_{n+1}$ becomes available. Show that

(a) $\bar{X}_{n+1}=\left(n \bar{X}_{n}+X_{n+1}\right) /(n+1)$.
(b) $s_{n+1}^{2}=\left((n-1) s_{n}^{2}+(n /(n+1))\left(X_{n+1}-\bar{X}_{n}\right)^{2}\right) / n$.

**Note (addendum).** Mathematical completion (problem hypotheses): Part (a) requires $n \ge 1$, and part (b) requires $n \ge 2$ so that $s_{n}^{2} = (n - 1)^{-1}\sum_{i=1}^{n}(X_{i} - \bar{X}_{n})^{2}$ is well-defined without dividing by zero (both identities hold deterministically for any real numbers $X_{1}, \dots, X_{n+1} \in \mathbb{R}$).

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 864-867; manuscript p. 146.

---

### Exercise 6.2

**Depends on:** Definition (6.23 exercise sampling notation), Definition 6.9, Definition (6.6 analog estimator of a transformed mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.2** For some integer $k$, set $\mu_{k}^{\prime}=\mathbb{E}\left[X^{k}\right]$. Construct an unbiased estimator $\widehat{\mu}_{k}^{\prime}$ for $\mu_{k}^{\prime}$. (Show that it is unbiased.)

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$, integer $k \ge 1$, and $\mathbb{E}|X|^{k} < \infty$ so that $\mu_{k}^{\prime} = \mathbb{E}[X^{k}]$ exists and is finite (for $k \ge 3$, this strengthens the baseline $\mathbb{E}[X^{2}] < \infty$ of `Definition (6.23 exercise sampling notation)`).

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 869-869; manuscript p. 147.

---

### Exercise 6.3

**Depends on:** Definition (6.23 exercise sampling notation), Definition (6.7 plug-in estimator), Definition 6.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.3** Consider the central moment $\mu_{k}=\mathbb{E}\left[(X-\mu)^{k}\right]$. Construct an estimator $\widehat{\mu}_{k}$ for $\mu_{k}$ without assuming known mean $\mu$. In general, do you expect $\widehat{\mu}_{k}$ to be biased or unbiased?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$, integer $k \ge 2$ (at $k = 1$, $\mu_{1} = 0$ and the sample-centered first moment vanishes identically), and $\mathbb{E}|X|^{k} < \infty$ so that both $\mu$ and $\mu_{k}$ exist and are finite.

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 871-871; manuscript p. 147.

---

### Exercise 6.4

**Depends on:** Exercise 6.2, Definition (6.10 sampling variance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.4** Calculate the variance $\operatorname{var}\left[\widehat{\mu}_{k}^{\prime}\right]$ of the estimator $\widehat{\mu}_{k}^{\prime}$ that you proposed in Exercise 6.2.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$, integer $k \ge 1$, and $\mathbb{E}[X^{2k}] < \infty$ so that $\operatorname{var}[\widehat{\mu}_{k}^{\prime}]$ exists and is finite.

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 873-873; manuscript p. 147.

---

### Exercise 6.5

**Depends on:** Exercise 6.2, Exercise 6.4, Definition (6.13 bias-corrected variance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.5** Propose an estimator of $\operatorname{var}\left[\widehat{\mu}_{k}^{\prime}\right]$. Does an unbiased version exist?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume integer $k \ge 1$ and $\mathbb{E}[X^{2k}] < \infty$; investigating unbiased estimation of $\operatorname{var}[\widehat{\mu}_{k}^{\prime}]$ across general finite-$2k$-moment distributions requires $n \ge 2$ (at $n = 1$, no unbiased variance estimator exists over nonparametric families).

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 875-875; manuscript p. 147.

---

### Exercise 6.6

**Depends on:** Definition (6.23 exercise sampling notation), Theorem 6.9, Theorem 2.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.6** Show that $\mathbb{E}[s] \leq \sigma$ where $s=\sqrt{s^{2}}$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Use Jensen's inequality (Theorem 2.9).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 2$ (so $s^{2}$ is well-defined) and $\mathbb{E}[X^{2}] < \infty$ with $\sigma = \sqrt{\sigma^{2}} \ge 0$.

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 877-877; manuscript p. 147.

---

### Exercise 6.7

**Depends on:** Definition (6.23 exercise sampling notation), Definition (6.17 normalized sample mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.7** Calculate $\mathbb{E}\left[\left(\bar{X}_{n}-\mu\right)^{3}\right]$, the skewness of $\bar{X}_{n}$. Under what condition is it zero?

**Note (addendum).** The exercise calls E[(X̄ₙ − μ)³] the skewness of X̄ₙ, but that quantity is its third central moment. Skewness, as defined in Exercise 2.15, is the third central moment divided by the cube of the standard deviation.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$ and $\mathbb{E}|X|^{3} < \infty$ so that the third central moment $\mathbb{E}[(\bar{X}_{n} - \mu)^{3}]$ exists and is finite (strengthening the baseline $\mathbb{E}[X^{2}] < \infty$ of `Definition (6.23 exercise sampling notation)`; if standardized skewness is also formed, assume $\sigma > 0$).

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 880-880; manuscript p. 147.

---

### Exercise 6.8

**Depends on:** Definition (6.23 exercise sampling notation)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.8** Show algebraically that $\widehat{\sigma}^{2}=n^{-1} \sum_{i=1}^{n}\left(X_{i}-\mu\right)^{2}-\left(\bar{X}_{n}-\mu\right)^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$; the identity is purely algebraic and holds deterministically for every tuple $(X_{1}, \dots, X_{n}) \in \mathbb{R}^{n}$ and every real constant $\mu \in \mathbb{R}$ without requiring distributional or moment assumptions.

**Note.** Asks for the algebraic variance decomposition printed as equation (6.1). Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 882-882; manuscript p. 147.

---

### Exercise 6.9

**Depends on:** Definition (6.23 exercise sampling notation), Definition (6.7 plug-in estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.9** Propose estimators for

(a) $\theta=\exp (\mathbb{E}[X])$.
(b) $\theta=\log (\mathbb{E}[\exp (X)])$.
(c) $\theta=\sqrt{\mathbb{E}\left[X^{4}\right]}$.
(d) $\theta=\operatorname{var}\left[X^{2}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$, together with the integrability conditions needed for each target parameter $\theta$ to exist and be finite: $\mathbb{E}|X| < \infty$ in (a); $\mathbb{E}[\exp(X)] < \infty$ in (b) (note $\exp(X) > 0$ ensures $\mathbb{E}[\exp(X)] > 0$ and $\frac{1}{n}\sum_{i=1}^{n}\exp(X_{i}) > 0$); and $\mathbb{E}[X^{4}] < \infty$ in (c) and (d) (with $n \ge 2$ if a bias-corrected sample variance is used in (d)).

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 884-889; manuscript p. 147.

---

### Exercise 6.10

**Depends on:** Definition (6.23 exercise sampling notation), Definition (6.7 plug-in estimator), Definition 6.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.10** Let $\theta=\mu^{2}$.

(a) Propose a plug-in estimator $\widehat{\theta}$ for $\theta$.
(b) Calculate $\mathbb{E}[\widehat{\theta}]$.
(c) Propose an unbiased estimator for $\theta$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}[X^{2}] < \infty$, with $n \ge 1$ in parts (a)-(b) and $n \ge 2$ in part (c) (at $n = 1$, no unbiased estimator of $\mu^{2}$ exists across distributions with unknown $\sigma^{2}$, since unbiasedness on point masses $\delta_{\mu}$ would force the estimator to equal $X_{1}^{2}$, which has expectation $\mu^{2} + \sigma^{2}$).

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 891-895; manuscript p. 147.

---

### Exercise 6.11

**Depends on:** Definition 6.9, Definition (6.10 sampling variance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.11** Let $p$ be the unknown probability that a given basketball player makes a free throw attempt. The player takes $n$ random free throws, of which she makes $X$ of the attempts.

(a) Find an unbiased estimator $\widehat{p}$ of $p$.
(b) Find $\operatorname{var}[\widehat{p}]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$, $p \in [0, 1]$, and that the $n$ free throw attempts are mutually independent $\mathrm{Bernoulli}(p)$ trials with constant success probability $p$, so $X \sim \mathrm{Binomial}(n, p)$.

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 897-900; manuscript p. 147.

---

### Exercise 6.12

**Depends on:** Theorem 6.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.12** We know that $\operatorname{var}\left[\bar{X}_{n}\right]=\sigma^{2} / n$.

(a) Find the standard deviation of $\bar{X}_{n}$.
(b) Suppose we know $\sigma^{2}$ and want our estimator to have a standard deviation smaller than a tolerance $\tau$. How large does n need to be to make this happen?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \in \mathbb{N}_{>0}$ ($n \ge 1$) and $0 \le \sigma^{2} < \infty$; part (b) additionally requires a strictly positive tolerance $\tau > 0$ (if $\tau \le 0$ and $\sigma > 0$, no finite $n$ satisfies $\operatorname{sd}[\bar{X}_{n}] < \tau$ or $\le \tau$).

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 902-905; manuscript p. 147.

---

### Exercise 6.13

**Depends on:** Definition (6.23 exercise sampling notation), Exercise 6.8, Definition (6.21 studentized ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.13** Find the covariance of $\widehat{\sigma}^{2}$ and $\bar{X}_{n}$. Under what condition is this zero?

This exercise shows that the zero correlation between the numerator and the denominator of the $t-$&#8288;ratio does not always hold when the random sample is not from a normal distribution.

**Hint (unverified, from source exercise, not a proof):**
Hint: Use the form obtained in Exercise 6.8.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 2$ (at $n = 1$, $\widehat{\sigma}^{2} = 0$ identically, so $\operatorname{cov}(\widehat{\sigma}^{2}, \bar{X}_{1}) = 0$ trivially for every distribution with $\mathbb{E}|X| < \infty$ regardless of skewness) and $\mathbb{E}|X|^{3} < \infty$ so that $\mathbb{E}[(\widehat{\sigma}^{2} - \mathbb{E}[\widehat{\sigma}^{2}])(\bar{X}_{n} - \mu)]$ exists and is finite (further assuming $\mathbb{E}[X^{4}] < \infty$ and non-degenerate $\widehat{\sigma}^{2}, X$ if $L^{2}$ covariance or correlation is considered; note also that the $t$-ratio denominator in the closing remark is $s = \sqrt{\frac{n}{n - 1}\widehat{\sigma}^{2}}$, a nonlinear square-root transform of $\widehat{\sigma}^{2}$).

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 907-907, 910-910; manuscript p. 148.

---

### Exercise 6.14

**Depends on:** Definition 6.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.14** Suppose that $X_{i}$ are i.n.i.d. (independent but not necessarily identically distributed) with $\mathbb{E}\left[X_{i}\right]=\mu_{i}$ and $\operatorname{var}\left[X_{i}\right]=\sigma_{i}^{2}$.

(a) Find $\mathbb{E}\left[\bar{X}_{n}\right]$.
(b) Find $\operatorname{var}\left[\bar{X}_{n}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$ and mutually independent $X_{1}, \dots, X_{n}$, with $\mathbb{E}|X_{i}| < \infty$ for all $i = 1, \dots, n$ in part (a) and $\mathbb{E}[X_{i}^{2}] < \infty$ ($\sigma_{i}^{2} < \infty$) for all $i = 1, \dots, n$ in part (b).

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 912-915; manuscript p. 148.

---

### Exercise 6.15

**Depends on:** Theorem 6.11, Definition (6.13 bias-corrected variance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.15** Suppose that $X_{i} \sim \mathrm{~N}\left(\mu_{X}, \sigma_{X}^{2}\right): i=1, \ldots, n_{1}$ and $Y_{i} \sim \mathrm{~N}\left(\mu_{Y}, \sigma_{Y}^{2}\right), i=1, \ldots, n_{2}$ are mutually independent. Set $\bar{X}_{n_{1}}=n_{1}^{-1} \sum_{i=1}^{n_{1}} X_{i}$ and $\bar{Y}_{n_{2}}=n_{2}^{-1} \sum_{i=1}^{n_{2}} Y_{i}$.

(a) Find $\mathbb{E}\left[\bar{X}_{n_{1}}-\bar{Y}_{n_{2}}\right]$.
(b) Find $\operatorname{var}\left[\bar{X}_{n_{1}}-\bar{Y}_{n_{2}}\right]$.
(c) Find the distribution of $\bar{X}_{n_{1}}-\bar{Y}_{n_{2}}$.
(d) Propose an estimator of $\operatorname{var}\left[\bar{X}_{n_{1}}-\bar{Y}_{n_{2}}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume all $n_{1} + n_{2}$ variables $\{X_{1}, \dots, X_{n_{1}}, Y_{1}, \dots, Y_{n_{2}}\}$ are jointly mutually independent with $\sigma_{X}^{2} > 0$ and $\sigma_{Y}^{2} > 0$; parts (a)-(c) require $n_{1} \ge 1$ and $n_{2} \ge 1$, while part (d) requires $n_{1} \ge 2$ and $n_{2} \ge 2$ when using bias-corrected sample variances.

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 917-922; manuscript p. 148.

---

### Exercise 6.16

**Depends on:** Definition (6.23 exercise sampling notation), Definition 6.12, Theorem 6.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.16** Let $X \sim U[0,1]$ and set $Y=\max _{1 \leq i \leq n} X_{i}$.

(a) Find the distribution and density function of $Y$.
(b) Find $\mathbb{E}[Y]$.
(c) Suppose that there is a sealed-bid highest-price auction ${ }^{1}$ for a contract. There are $n$ individual bidders with independent random valuations, each drawn from $U[0,1]$. Assume for simplicity that each bidder bids their private valuation. What is the expected winning bid?

${ }^{1}$ The winner is the bidder who makes the highest bid. The winner pays the amount they bid.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$ and that $X_{1}, \dots, X_{n}$ are i.i.d. $\mathrm{Uniform}[0, 1]$ random variables (specify piecewise values across $(-\infty, 0)$, $[0, 1]$, and $(1, \infty)$ for the distribution and density functions in part (a)).

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 924-928, 938-938; manuscript p. 148.

---

### Exercise 6.17

**Depends on:** Definition (6.23 exercise sampling notation), Definition 6.12, Theorem 6.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 6.17** Let $X \sim U[0,1]$ and set $Y=X_{(n-1)}$, the $n-1$ order statistic.

(a) Find the distribution and density function of $Y$.
(b) Find $\mathbb{E}[Y]$.
(c) Suppose that there is a sealed-bid second-price auction ${ }^{2}$ for a book on econometrics. There are $n$ individual bidders with independent random valuations, each drawn from $U[0,1]$. Auction theory predicts that each bidder bids their private valuation. What is the expected winning bid?

${ }^{2}$ The winner is the bidder who makes the highest bid. The winner pays the amount of second-highest bid.

**Note (addendum).** Part (c) asks for the expected winning bid, but in a second-price auction the winning bid is the highest bid, while the winner pays the second-highest bid (footnote 2). Parts (a) and (b) lead to the expected second-highest value, which is the expected price paid. Read literally, part (c) asks instead for the expectation of the highest bid, as in Exercise 6.16(c).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 2$ so that the $(n - 1)$&#8288;st order statistic $X_{(n-1)}$ and the second-highest bid in part (c) exist, with $X_{1}, \dots, X_{n}$ i.i.d. $\mathrm{Uniform}[0, 1]$.

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 930-934, 940-940; manuscript p. 148.
