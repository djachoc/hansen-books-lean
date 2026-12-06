<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch13.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 13 entries (13 Exercise); 13 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 13.1

**Depends on:** Definition (13.12 two-sided likelihood ratio test), Definition (13.8 t statistic for a mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.1** Take the Bernoulli model with probability parameter $p$. We want a test for $\mathbb{H}_{0}: p=0.05$ against $\mathbb{H}_{1}: p \neq 0.05$.

(a) Develop a test based on the sample mean $\bar{X}_{n}$.

(b) Find the likelihood ratio statistic.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume parameter space $p \in (0, 1)$ (or $[0, 1]$ for unconstrained optimization), a specified significance level $\alpha \in (0, 1)$, and the continuous-extension convention $0\log 0 := 0$ when evaluating the maximized Bernoulli log-likelihood on the positive-probability boundary events $\{\bar{X}_{n} = 0\}$ and $\{\bar{X}_{n} = 1\}$ (and if part (a) uses a sample-variance denominator rather than the null variance $p_{0}(1 - p_{0})$, assume $n \ge 2$ together with a convention on $\{\bar{X}_{n} \in \{0, 1\}\}$ where $s^{2} = 0$).

**Note.** Section 13.19 specifies an i.i.d. sample of size n from the given distribution for every question concerning development of a test. Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 772-776; manuscript p. 293.

---

### Exercise 13.2

**Depends on:** Definition (13.12 two-sided likelihood ratio test), Definition (13.8 t statistic for a mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.2** Take the Poisson model with parameter $\lambda$. We want a test for $\mathbb{H}_{0}: \lambda=1$ against $\mathbb{H}_{1}: \lambda \neq 1$.

(a) Develop a test based on the sample mean $\bar{X}_{n}$.

(b) Find the likelihood ratio statistic.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume parameter space $\lambda \in (0, \infty)$ (`Definition (3.6 Poisson distribution)`), a specified significance level $\alpha \in (0, 1)$, and on the positive-probability boundary event $\{\bar{X}_{n} = 0\}$ (which occurs with probability $e^{-n\lambda} > 0$) interpret the unconstrained log-likelihood maximum via its continuous boundary extension at $\lambda = 0$ ($0\log 0 := 0$), along with a zero-denominator convention on $\{\bar{X}_{n} = 0\}$ or $\{s^{2} = 0\}$ ($n \ge 2$) if plug-in studentization is used in part (a).

**Note.** Section 13.19 specifies an i.i.d. sample of size n from the given distribution for every question concerning development of a test. Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 778-782; manuscript p. 294.

---

### Exercise 13.3

**Depends on:** Definition (13.12 two-sided likelihood ratio test), Definition (13.8 t statistic for a mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.3** Take the exponential model with parameter $\lambda$. We want a test for $\mathbb{H}_{0}: \lambda=1$ against $\mathbb{H}_{1}: \lambda \neq 1$.

(a) Develop a test based on the sample mean $\bar{X}_{n}$.

(b) Find the likelihood ratio statistic.

**Note (addendum).** Mathematical completion (problem hypotheses and notation): Follow `Definition (3.9 exponential distribution)`, which parameterizes the exponential density by its scale/mean parameter $\lambda > 0$, $f(x \mid \lambda) = \lambda^{-1}\exp(-x/\lambda)$ for $x \ge 0$ (rather than the rate parameterization $\lambda\exp(-\lambda x)$), assume a specified significance level $\alpha \in (0, 1)$ (and $n \ge 2$ if sample variance $s^{2}$ is used in part (a)), and note $\mathbb{P}_{\lambda}[\bar{X}_{n} > 0] = 1$.

**Note.** Section 13.19 specifies an i.i.d. sample of size n from the given distribution for every question concerning development of a test. Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 784-788; manuscript p. 294.

---

### Exercise 13.4

**Depends on:** Definition (13.12 two-sided likelihood ratio test)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.4** Take the Pareto model with parameter $\alpha$. We want a test for $\mathbb{H}_{0}: \alpha=4$ against $\mathbb{H}_{1}: \lambda \neq 4$.

(a) Find the likelihood ratio statistic.

**Note (printed slip).** The model parameter and null use α, while the printed alternative uses λ. Read the alternative as α ≠ 4.

**Note (addendum).** Mathematical completion (problem hypotheses and notation): Following `Exercise 10.3` (which specializes `Definition (3.21 Pareto distribution)` by fixing the scale/minimum parameter $\beta = 1$), assume the single-parameter Pareto density $f(x \mid \alpha) = \alpha x^{-(\alpha + 1)}$ for $x \ge 1$ with parameter space $\alpha \in (0, \infty)$ (or, more generally, a known fixed threshold $\beta > 0$ with $X_{i} \ge \beta$; note $\mathbb{P}_{\alpha}[\sum_{i=1}^{n}\log(X_{i}/\beta) > 0] = 1$), and read $\alpha \ne 4$ in the printed alternative.

**Note.** Section 13.19 specifies an i.i.d. sample of size n from the given distribution for every question concerning development of a test. Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 790-792; manuscript p. 294.

---

### Exercise 13.5

**Depends on:** Theorem 13.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.5** Take the model $X \sim \mathrm{~N}\left(\mu, \sigma^{2}\right)$. Propose a test for $\mathbb{H}_{0}: \mu=1$ against $\mathbb{H}_{1}: \mu \neq 1$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume unknown positive variance $\sigma^{2} \in (0, \infty)$, sample size $n \ge 2$ (so $s^{2}$ is defined and $s^{2} > 0$ almost surely), and a researcher-chosen significance level $\alpha \in (0, 1)$.

**Note.** Section 13.19 specifies an i.i.d. sample of size n from the given distribution for every question concerning development of a test. Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 794-794; manuscript p. 294.

---

### Exercise 13.6

**Depends on:** Definition (13.8 t statistic for a mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.6** Test the following hypotheses against two-sided alternatives using the given information. In the following, $\bar{X}_{n}$ is the sample mean, $s\left(\bar{X}_{n}\right)$ is its standard error, $s^{2}$ is the sample variance, $n$ the sample size, and $\mu=\mathbb{E}[X]$.

(a) $\mathbb{H}_{0}: \mu=0, \bar{X}_{n}=1.2, s\left(\bar{X}_{n}\right)=0.4$.

(b) $\mathbb{H}_{0}: \mu=0, \bar{X}_{n}=-1.6, s\left(\bar{X}_{n}\right)=0.9$.

(c) $\mathbb{H}_{0}: \mu=0, \bar{X}_{n}=-3.5, s^{2}=36, n=100$.

(d) $\mathbb{H}_{0}: \mu=1, \bar{X}_{n}=0.4, s^{2}=100, n=1000$.

**Note (addendum).** Mathematical completion (problem hypotheses): Because parts (a) and (b) omit the sample size $n$ and no normality assumption is stated in (a)--(d), assume i.i.d. observations from a distribution with finite positive variance $0 < \operatorname{var}[X] < \infty$ in the large-sample regime of `Theorem 13.3` and `Theorem 13.4`, together with a specified significance level $\alpha \in (0, 1)$ (conventionally $\alpha = 0.05$, or report asymptotic normal two-sided p-values).

**Note.** Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 796-804; manuscript p. 294.

---

### Exercise 13.7

**Depends on:** Definition (13.12 two-sided likelihood ratio test)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.7** In a likelihood model with parameter $\lambda$ a colleague tests $\mathbb{H}_{0}: \lambda=1$ against $\mathbb{H}_{1}: \lambda \neq 1$. They claim to find a negative likelihood ratio statistic, $\mathrm{LR}=-3.4$. What do you think? What do you conclude?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume a parametric model with parameter space $\Lambda$ containing the hypothesized value $\lambda_{0} = 1 \in \Lambda$ (or, if additional nuisance parameters are present, a null subset $\Lambda_{0} \subseteq \Lambda$ corresponding to $\lambda = 1$) and a finite-valued log-likelihood $\ell_{n}$ evaluated on the same sample under `Definition (13.12 two-sided likelihood ratio test)` or `Definition (13.16 likelihood ratio test for a composite null)`.

**Note.** Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 806-806; manuscript p. 294.

---

### Exercise 13.8

**Depends on:** Definition (13.15 p-value), Definition 13.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.8** You teach a section of undergraduate statistics for economists with 100 students. You give the students an assignment: They are to find a creative variable (for example snowfall in Wisconsin), calculate the correlation of their selected variable with stock price returns, and test the hypothesis that the correlation is zero. Assuming that each of the 100 students selects a variable which is truly unrelated to stock price returns, how many of the 100 students do you expect to obtain a p-value which is significant at the 5\% level? Consequently, how should we interpret their results?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume each student $j \in \{1, \dots, 100\}$ observes an i.i.d. paired sample $\{(Y_{t}, X_{j,t})\}_{t=1}^{n}$ ($n \ge 3$) in which stock returns $Y_{t}$ and variable $X_{j,t}$ have finite positive variances and are statistically independent (not merely uncorrelated, since without independence or conditional homoskedasticity and finite fourth moments the usual correlation $t$-statistic need not have null variance $1$), and assume each student's two-sided test has exact Type I error probability $0.05$ under the null (or treat the large-sample $0.05$ approximation as exact; for the formal multiple-testing framework see `hansen_2022_econometrics :: Definition (9.20 multiple testing)` and `hansen_2022_econometrics :: Result (9.20 Bonferroni correction)`). Note also that if all $100$ students use the same stock-return series $\{Y_{t}\}$, their $100$ test indicators need not be mutually independent across $j$, although expected counts depend only on marginal rejection probabilities.

**Note.** Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 808-808; manuscript p. 294.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Exercise 13.9

**Depends on:** Definition 13.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.9** Take the model $X \sim \mathrm{~N}(\mu, 1)$. Consider testing $\mathbb{H}_{0}: \mu \in\{0,1\}$ against $\mathbb{H}_{1}: \mu \notin\{0,1\}$. Consider the test statistic

$$
T=\min \left\{\left|\sqrt{n} \bar{X}_{n}\right|,\left|\sqrt{n}\left(\bar{X}_{n}-1\right)\right|\right\} .
$$

Let the critical value be the $1-\alpha$ quantile of the random variable $\min \{|Z|,|Z-\sqrt{n}|\}$, where $Z \sim \mathrm{~N}(0,1)$. Show that $\mathbb{P}[T>c \mid \mu=0]=\mathbb{P}[T>c \mid \mu=1]=\alpha$. Conclude that the size of the test $\phi_{n}=\mathbb{1}\{T>c\}$ is $\alpha$.

This is an example where the null distribution is the same under different points in a composite null. The test $\phi_{n}=1(T>c)$ is called a **similar test** because $\inf _{\theta_{0} \in \Theta_{0}} \mathbb{P}\left[T>c \mid \theta=\theta_{0}\right]=\sup _{\theta_{0} \in \Theta_{0}} \mathbb{P}\left[T>c \mid \theta=\theta_{0}\right]$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Use the fact that $Z$ and $-Z$ have the same distribution.

**Note (addendum).** Mathematical completion (problem hypotheses and notation): Assume an i.i.d. sample $(X_{1}, \dots, X_{n})$ of size $n \ge 1$ from $\mathrm{N}(\mu, 1)$ and $\alpha \in (0, 1)$; note that $W := \min\{|Z|, |Z - \sqrt{n}|\}$ ($Z \sim \mathrm{N}(0, 1)$) has a continuous, strictly increasing CDF on $[0, \infty)$ so its $1 - \alpha$ quantile $c > 0$ uniquely satisfies $\mathbb{P}[W > c] = \alpha$, and "size" in the conclusion refers to **uniform size** over $\Theta_{0} = \{0, 1\}$ (`Definition 13.10`).

**Note.** Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 810-816, 820-820; manuscript p. 294.

---

### Exercise 13.10

**Depends on:** Definition (13.15 p-value), Result (13.7 interpretation of nonrejection)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.10** The government implements a new banking policy. You want to assess whether the policy has had an impact. You gather information on 10 affected banks (so your sample size is $n=10$). You conduct a t-test for the effectiveness of the policy and obtain a p-value of 0.20. Since the test is insignificant what should you conclude? In particular, should you write "The policy has no effect"?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the $n = 10$ bank-level policy-impact observations $(X_{1}, \dots, X_{10})$ form an i.i.d. sample from a population with mean $\theta = \mathbb{E}[X_{i}]$ (testing $\mathbb{H}_{0} : \theta = 0$) and finite positive variance $\sigma^{2} \in (0, \infty)$, evaluated at a pre-specified conventional significance level $\alpha \in (0, 0.20)$ (e.g., $\alpha = 0.05$) in the framework of Section 13.7 (`Result (13.7 interpretation of nonrejection)`).

**Note.** Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 822-822; manuscript p. 295.

---

### Exercise 13.11

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.11** You have two samples (Madison and Ann Arbor) of monthly rents paid by $n$ individuals in each sample. You want to test the hypothesis that the average rent in the two cities is the same. Construct an appropriate test.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the two city samples $\{X_{1,i}\}_{i=1}^{n}$ and $\{X_{2,i}\}_{i=1}^{n}$ are **mutually independent** of one another (not paired), each i.i.d. of size $n \ge 2$ with finite means $\mu_{1}, \mu_{2} \in \mathbb{R}$ and finite variances $\sigma_{1}^{2}, \sigma_{2}^{2} < \infty$ satisfying $\sigma_{1}^{2} + \sigma_{2}^{2} > 0$ (no equal-variance or normality restriction is imposed in general), and fix a target asymptotic significance level $\alpha \in (0, 1)$.

**Note.** Section 13.19 specifies an i.i.d. sample of size n from the given distribution for every question concerning development of a test. Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 824-824; manuscript p. 295.

---

### Exercise 13.12

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.12** You have two samples (mathematics and literature) of size $n$ of the length of a Ph.D. thesis measured by the number of characters. You believe the Pareto model fits the distribution of "length" well. You want to test the hypothesis that the Pareto parameter is the same in the two disciplines. Construct an appropriate test.

**Note (addendum).** Mathematical completion (problem hypotheses and notation): Assume the mathematics and literature samples $\{X_{1,i}\}_{i=1}^{n}$ and $\{X_{2,i}\}_{i=1}^{n}$ are mutually independent i.i.d. continuous Pareto samples (`Definition (3.21 Pareto distribution)`, $f(x \mid \alpha_{g}, \beta_{g}) = \alpha_{g}\beta_{g}^{\alpha_{g}}x^{-(\alpha_{g}+1)}$ for $x \ge \beta_{g}$, $\alpha_{g} > 0$, $g \in \{1, 2\}$), fix an asymptotic significance level $\alpha_{\mathrm{sig}} \in (0, 1)$ (distinct from the Pareto shape symbol $\alpha_{g}$), and specify the minimum-length scale parameters $\beta_{1}, \beta_{2} > 0$—either treated as known positive lower bounds (reducing $X_{g,i}/\beta_{g} \ge 1$ to the single-parameter Pareto model of `Exercise 10.3`) or estimated consistently at rate $O_{p}(n^{-1})$ by the sample minima $\widehat{\beta}_{g} = \min_{1 \le i \le n} X_{g,i}$ with $n \ge 2$.

**Note.** Section 13.19 specifies an i.i.d. sample of size n from the given distribution for every question concerning development of a test. Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 826-826; manuscript p. 295.

---

### Exercise 13.13

**Depends on:** Definition 13.9, Definition 13.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.13** You design a statistical test of some hypothesis $\mathbb{H}_{0}$ which has asymptotic size 5\% but you are unsure of the approximation in finite samples. You run a simulation experiment on your computer to check if the asymptotic distribution is a good approximation. You generate data which satisfies $\mathbb{H}_{0}$. On each simulated sample, you compute the test. Out of $B=50$ independent trials you find 5 rejections and 45 acceptances.

(a) Based on the $B=50$ simulation trials, what is your estimate $\widehat{p}$ of $p$, the probability of rejection?

(b) Find the asymptotic distribution for $\sqrt{B}(\widehat{p}-p)$ as $B \rightarrow \infty$.

(c) Test the hypothesis that $p=0.05$ against $p \neq 0.05$. Does the simulation evidence support or reject the hypothesis that the size is $5 \%$?

**Hint (unverified, from source exercise, not a proof):**
Hint: $\mathbb{P}[|N(0,1)| \geq 1.96]=0.05$.

Hint: There may be more than one method to implement a test. That is okay. It is sufficient to describe one method.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume all $B$ Monte Carlo trials are independent **and identically distributed** replications generated from a single fixed null distribution $F_{0}$ at a fixed finite sample size $n$ (so the rejection indicators are i.i.d. $\mathrm{Bernoulli}(p)$ with $p = \mathbb{P}_{F_{0}}[\text{Reject at sample size } n]$; compare `hansen_2022_econometrics :: Procedure (9.18 Monte Carlo simulation)` and `hansen_2022_econometrics :: Result (9.18 precision of simulated rejection probabilities)`), assume $p \in (0, 1)$ in part (b) so the asymptotic normal variance $p(1 - p)$ is strictly positive, and adopt significance level $0.05$ (using the asymptotic normal approximation suggested by the first hint) in part (c).

**Note.** Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 828-834; manuscript p. 295.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
