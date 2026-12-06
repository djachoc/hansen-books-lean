<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch13.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 13 entries (13 Exercise); 13 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 13.1

**Depends on:** Definition (13.12 two-sided likelihood ratio test), Definition (13.8 t statistic for a mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.1** Take the Bernoulli model with probability parameter $p$. We want a test for $ℍ _ {0}: p=0.05$ against $ℍ _ {1}: p \neq 0.05$.

(a) Develop a test based on the sample mean $\bar{X} _ {n}$.

(b) Find the likelihood ratio statistic.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume parameter space $p \in (0, 1)$ (or $[0, 1]$ for unconstrained optimization), a specified significance level $\alpha \in (0, 1)$, and the continuous-extension convention $0\log 0 := 0$ when evaluating the maximized Bernoulli log-likelihood on the positive-probability boundary events $\lbrace\bar{X} _ {n} = 0\rbrace$ and $\lbrace\bar{X} _ {n} = 1\rbrace$ (and if part (a) uses a sample-variance denominator rather than the null variance $p _ {0}(1 - p _ {0})$, assume $n \ge 2$ together with a convention on $\lbrace\bar{X} _ {n} \in \lbrace0, 1\rbrace\rbrace$ where $s^{2} = 0$).

**Note.** Section 13.19 specifies an i.i.d. sample of size n from the given distribution for every question concerning development of a test. Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 772-776; manuscript p. 293.

---

### Exercise 13.2

**Depends on:** Definition (13.12 two-sided likelihood ratio test), Definition (13.8 t statistic for a mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.2** Take the Poisson model with parameter $\lambda$. We want a test for $ℍ _ {0}: \lambda=1$ against $ℍ _ {1}: \lambda \neq 1$.

(a) Develop a test based on the sample mean $\bar{X} _ {n}$.

(b) Find the likelihood ratio statistic.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume parameter space $\lambda \in (0, \infty)$ (`Definition (3.6 Poisson distribution)`), a specified significance level $\alpha \in (0, 1)$, and on the positive-probability boundary event $\lbrace\bar{X} _ {n} = 0\rbrace$ (which occurs with probability $e^{-n\lambda} \gt 0$) interpret the unconstrained log-likelihood maximum via its continuous boundary extension at $\lambda = 0$ ($0\log 0 := 0$), along with a zero-denominator convention on $\lbrace\bar{X} _ {n} = 0\rbrace$ or $\lbrace s^{2} = 0\rbrace$ ($n \ge 2$) if plug-in studentization is used in part (a).

**Note.** Section 13.19 specifies an i.i.d. sample of size n from the given distribution for every question concerning development of a test. Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 778-782; manuscript p. 294.

---

### Exercise 13.3

**Depends on:** Definition (13.12 two-sided likelihood ratio test), Definition (13.8 t statistic for a mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.3** Take the exponential model with parameter $\lambda$. We want a test for $ℍ _ {0}: \lambda=1$ against $ℍ _ {1}: \lambda \neq 1$.

(a) Develop a test based on the sample mean $\bar{X} _ {n}$.

(b) Find the likelihood ratio statistic.

**Note (addendum).** Mathematical completion (problem hypotheses and notation): Follow `Definition (3.9 exponential distribution)`, which parameterizes the exponential density by its scale/mean parameter ${\lambda \gt 0}$, $f(x \mid \lambda) = \lambda^{-1}\exp(-x/\lambda)$ for $x \ge 0$ (rather than the rate parameterization $\lambda\exp(-\lambda x){}$), assume a specified significance level $\alpha \in (0, 1)$ (and $n \ge 2$ if sample variance $s^{2}$ is used in part (a)), and note $ℙ _ {\lambda}[\bar{X} _ {n} \gt 0] = 1$.

**Note.** Section 13.19 specifies an i.i.d. sample of size n from the given distribution for every question concerning development of a test. Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 784-788; manuscript p. 294.

---

### Exercise 13.4

**Depends on:** Definition (13.12 two-sided likelihood ratio test)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.4** Take the Pareto model with parameter $\alpha$. We want a test for $ℍ _ {0}: \alpha=4$ against $ℍ _ {1}: \lambda \neq 4$.

(a) Find the likelihood ratio statistic.

**Note (printed slip).** The model parameter and null use α, while the printed alternative uses λ. Read the alternative as α ≠ 4.

**Note (addendum).** Mathematical completion (problem hypotheses and notation): Following `Exercise 10.3` (which specializes `Definition (3.21 Pareto distribution)` by fixing the scale/minimum parameter $\beta = 1$), assume the single-parameter Pareto density $f(x \mid \alpha) = \alpha x^{-(\alpha + 1)}$ for $x \ge 1$ with parameter space $\alpha \in (0, \infty)$ (or, more generally, a known fixed threshold ${\beta \gt 0}$ with $X _ {i} \ge \beta$; note $ℙ _ {\alpha}[\sum _ {i=1}^{n}\log(X _ {i}/\beta) \gt 0] = 1$), and read ${\alpha \ne 4}$ in the printed alternative.

**Note.** Section 13.19 specifies an i.i.d. sample of size n from the given distribution for every question concerning development of a test. Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 790-792; manuscript p. 294.

---

### Exercise 13.5

**Depends on:** Theorem 13.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.5** Take the model $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$. Propose a test for $ℍ _ {0}: \mu=1$ against $ℍ _ {1}: \mu \neq 1$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume unknown positive variance $\sigma^{2} \in (0, \infty)$, sample size $n \ge 2$ (so $s^{2}$ is defined and $s^{2} \gt 0$ almost surely), and a researcher-chosen significance level $\alpha \in (0, 1)$.

**Note.** Section 13.19 specifies an i.i.d. sample of size n from the given distribution for every question concerning development of a test. Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 794-794; manuscript p. 294.

---

### Exercise 13.6

**Depends on:** Definition (13.8 t statistic for a mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.6** Test the following hypotheses against two-sided alternatives using the given information. In the following, $\bar{X} _ {n}$ is the sample mean, $s\left(\bar{X} _ {n}\right)$ is its standard error, $s^{2}$ is the sample variance, $n$ the sample size, and $\mu=𝔼[X]$.

(a) $ℍ _ {0}: \mu=0, \bar{X} _ {n}=1.2, s\left(\bar{X} _ {n}\right)=0.4$.

(b) $ℍ _ {0}: \mu=0, \bar{X} _ {n}=-1.6, s\left(\bar{X} _ {n}\right)=0.9$.

(c) $ℍ _ {0}: \mu=0, \bar{X} _ {n}=-3.5, s^{2}=36, n=100$.

(d) $ℍ _ {0}: \mu=1, \bar{X} _ {n}=0.4, s^{2}=100, n=1000$.

**Note (addendum).** Mathematical completion (problem hypotheses): Because parts (a) and (b) omit the sample size $n$ and no normality assumption is stated in (a)--(d), assume i.i.d. observations from a distribution with finite positive variance $0 \lt \mathop{\mathrm{var}}\nolimits[X] \lt \infty$ in the large-sample regime of `Theorem 13.3` and `Theorem 13.4`, together with a specified significance level $\alpha \in (0, 1)$ (conventionally $\alpha = 0.05$, or report asymptotic normal two-sided p-values).

**Note.** Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 796-804; manuscript p. 294.

---

### Exercise 13.7

**Depends on:** Definition (13.12 two-sided likelihood ratio test)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.7** In a likelihood model with parameter $\lambda$ a colleague tests $ℍ _ {0}: \lambda=1$ against $ℍ _ {1}: \lambda \neq 1$. They claim to find a negative likelihood ratio statistic, $\mathrm{LR}=-3.4$. What do you think? What do you conclude?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume a parametric model with parameter space $\Lambda$ containing the hypothesized value $\lambda _ {0} = 1 \in \Lambda$ (or, if additional nuisance parameters are present, a null subset $\Lambda _ {0} \subseteq \Lambda$ corresponding to $\lambda = 1$) and a finite-valued log-likelihood $\ell _ {n}$ evaluated on the same sample under `Definition (13.12 two-sided likelihood ratio test)` or `Definition (13.16 likelihood ratio test for a composite null)`.

**Note.** Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 806-806; manuscript p. 294.

---

### Exercise 13.8

**Depends on:** Definition (13.15 p-value), Definition 13.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.8** You teach a section of undergraduate statistics for economists with 100 students. You give the students an assignment: They are to find a creative variable (for example snowfall in Wisconsin), calculate the correlation of their selected variable with stock price returns, and test the hypothesis that the correlation is zero. Assuming that each of the 100 students selects a variable which is truly unrelated to stock price returns, how many of the 100 students do you expect to obtain a p-value which is significant at the 5\% level? Consequently, how should we interpret their results?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume each student $j \in \lbrace1, \dots, 100\rbrace$ observes an i.i.d. paired sample $\lbrace(Y _ {t}, X _ {j,t})\rbrace _ {t=1}^{n}$ ($n \ge 3$) in which stock returns $Y _ {t}$ and variable $X _ {j,t}$ have finite positive variances and are statistically independent (not merely uncorrelated, since without independence or conditional homoskedasticity and finite fourth moments the usual correlation $t$-statistic need not have null variance ${1}$), and assume each student's two-sided test has exact Type I error probability ${0.05}$ under the null (or treat the large-sample ${0.05}$ approximation as exact; for the formal multiple-testing framework see `hansen_2022_econometrics :: Definition (9.20 multiple testing)` and `hansen_2022_econometrics :: Result (9.20 Bonferroni correction)`). Note also that if all ${100}$ students use the same stock-return series $\lbrace Y _ {t}\rbrace$, their ${100}$ test indicators need not be mutually independent across $j$, although expected counts depend only on marginal rejection probabilities.

**Note.** Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 808-808; manuscript p. 294.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Exercise 13.9

**Depends on:** Definition 13.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.9** Take the model $X \sim \mathrm{\nobreakspace N}(\mu, 1)$. Consider testing $ℍ _ {0}: \mu \in\lbrace0,1\rbrace$ against $ℍ _ {1}: \mu \notin\lbrace0,1\rbrace$. Consider the test statistic

$$
    T=\min \left\lbrace\left\vert\sqrt{n} \bar{X} _ {n}\right\vert,\left\vert\sqrt{n}\left(\bar{X} _ {n}-1\right)\right\vert\right\rbrace .
$$

Let the critical value be the $1-\alpha$ quantile of the random variable $\min \lbrace\vert Z\vert,\vert Z-\sqrt{n}\vert\rbrace$, where $Z \sim \mathrm{\nobreakspace N}(0,1)$. Show that $ℙ[T\gt c \mid \mu=0]=ℙ[T\gt c \mid \mu=1]=\alpha$. Conclude that the size of the test $\phi _ {n}=\mathbb{1}\lbrace T\gt c\rbrace$ is $\alpha$.

This is an example where the null distribution is the same under different points in a composite null. The test $\phi _ {n}=1(T\gt c)$ is called a **similar test** because $\inf _ {\theta _ {0} \in \Theta _ {0}} ℙ\left[T\gt c \mid \theta=\theta _ {0}\right]=\sup _ {\theta _ {0} \in \Theta _ {0}} ℙ\left[T\gt c \mid \theta=\theta _ {0}\right]$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Use the fact that $Z$ and $-Z$ have the same distribution.

**Note (addendum).** Mathematical completion (problem hypotheses and notation): Assume an i.i.d. sample $(X _ {1}, \dots, X _ {n})$ of size $n \ge 1$ from $\mathrm{N}(\mu, 1)$ and $\alpha \in (0, 1)$; note that $W := \min\lbrace\vert Z\vert, \vert Z - \sqrt{n}\vert\rbrace$ ($Z \sim \mathrm{N}(0, 1){}$) has a continuous, strictly increasing CDF on $[0, \infty)$ so its $1 - \alpha$ quantile $c \gt 0$ uniquely satisfies $ℙ[W \gt c] = \alpha$, and "size" in the conclusion refers to **uniform size** over $\Theta _ {0} = \lbrace0, 1\rbrace$ (`Definition 13.10`).

**Note.** Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 810-816, 820-820; manuscript p. 294.

---

### Exercise 13.10

**Depends on:** Definition (13.15 p-value), Result (13.7 interpretation of nonrejection)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.10** The government implements a new banking policy. You want to assess whether the policy has had an impact. You gather information on 10 affected banks (so your sample size is $n=10$). You conduct a t-test for the effectiveness of the policy and obtain a p-value of 0.20. Since the test is insignificant what should you conclude? In particular, should you write "The policy has no effect"?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the $n = 10$ bank-level policy-impact observations $(X _ {1}, \dots, X _ {10})$ form an i.i.d. sample from a population with mean $\theta = 𝔼[X _ {i}]$ (testing $ℍ _ {0} : \theta = 0$) and finite positive variance $\sigma^{2} \in (0, \infty)$, evaluated at a pre-specified conventional significance level $\alpha \in (0, 0.20)$ (e.g., $\alpha = 0.05$) in the framework of Section 13.7 (`Result (13.7 interpretation of nonrejection)`).

**Note.** Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 822-822; manuscript p. 295.

---

### Exercise 13.11

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.11** You have two samples (Madison and Ann Arbor) of monthly rents paid by $n$ individuals in each sample. You want to test the hypothesis that the average rent in the two cities is the same. Construct an appropriate test.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the two city samples $\lbrace X _ {1,i}\rbrace _ {i=1}^{n}$ and $\lbrace X _ {2,i}\rbrace _ {i=1}^{n}$ are **mutually independent** of one another (not paired), each i.i.d. of size $n \ge 2$ with finite means $\mu _ {1}, \mu _ {2} \in ℝ$ and finite variances $\sigma _ {1}^{2}, \sigma _ {2}^{2} \lt \infty$ satisfying $\sigma _ {1}^{2} + \sigma _ {2}^{2} \gt 0$ (no equal-variance or normality restriction is imposed in general), and fix a target asymptotic significance level $\alpha \in (0, 1)$.

**Note.** Section 13.19 specifies an i.i.d. sample of size n from the given distribution for every question concerning development of a test. Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 824-824; manuscript p. 295.

---

### Exercise 13.12

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.12** You have two samples (mathematics and literature) of size $n$ of the length of a Ph.D. thesis measured by the number of characters. You believe the Pareto model fits the distribution of "length" well. You want to test the hypothesis that the Pareto parameter is the same in the two disciplines. Construct an appropriate test.

**Note (addendum).** Mathematical completion (problem hypotheses and notation): Assume the mathematics and literature samples $\lbrace X _ {1,i}\rbrace _ {i=1}^{n}$ and $\lbrace X _ {2,i}\rbrace _ {i=1}^{n}$ are mutually independent i.i.d. continuous Pareto samples (`Definition (3.21 Pareto distribution)`, $f(x \mid \alpha _ {g}, \beta _ {g}) = \alpha _ {g}\beta _ {g}^{\alpha _ {g}}x^{-(\alpha _ {g}+1)}$ for $x \ge \beta _ {g}$, $\alpha _ {g} \gt 0$, $g \in \lbrace1, 2\rbrace$), fix an asymptotic significance level $\alpha _ {\mathrm{sig}} \in (0, 1)$ (distinct from the Pareto shape symbol $\alpha _ {g}$), and specify the minimum-length scale parameters $\beta _ {1}, \beta _ {2} \gt 0$—either treated as known positive lower bounds (reducing $X _ {g,i}/\beta _ {g} \ge 1$ to the single-parameter Pareto model of `Exercise 10.3`) or estimated consistently at rate $O _ {p}(n^{-1})$ by the sample minima $\widehat{\beta} _ {g} = \min _ {1 \le i \le n} X _ {g,i}$ with $n \ge 2$.

**Note.** Section 13.19 specifies an i.i.d. sample of size n from the given distribution for every question concerning development of a test. Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 826-826; manuscript p. 295.

---

### Exercise 13.13

**Depends on:** Definition 13.9, Definition 13.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.13** You design a statistical test of some hypothesis $ℍ _ {0}$ which has asymptotic size 5\% but you are unsure of the approximation in finite samples. You run a simulation experiment on your computer to check if the asymptotic distribution is a good approximation. You generate data which satisfies $ℍ _ {0}$. On each simulated sample, you compute the test. Out of $B=50$ independent trials you find 5 rejections and 45 acceptances.

(a) Based on the $B=50$ simulation trials, what is your estimate $\widehat{p}$ of $p$, the probability of rejection?

(b) Find the asymptotic distribution for $\sqrt{B}(\widehat{p}-p)$ as $B \rightarrow \infty$.

(c) Test the hypothesis that $p=0.05$ against $p \neq 0.05$. Does the simulation evidence support or reject the hypothesis that the size is $5 {\char"25}$?

**Hint (unverified, from source exercise, not a proof):**
Hint: $ℙ[\vert N(0,1)\vert \geq 1.96]=0.05$.

Hint: There may be more than one method to implement a test. That is okay. It is sufficient to describe one method.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume all $B$ Monte Carlo trials are independent **and identically distributed** replications generated from a single fixed null distribution $F _ {0}$ at a fixed finite sample size $n$ (so the rejection indicators are i.i.d. $\mathrm{Bernoulli}(p)$ with $p = ℙ _ {F _ {0}}[\text{Reject at sample size } n]$; compare `hansen_2022_econometrics :: Procedure (9.18 Monte Carlo simulation)` and `hansen_2022_econometrics :: Result (9.18 precision of simulated rejection probabilities)`), assume $p \in (0, 1)$ in part (b) so the asymptotic normal variance $p(1 - p)$ is strictly positive, and adopt significance level ${0.05}$ (using the asymptotic normal approximation suggested by the first hint) in part (c).

**Note.** Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 828-834; manuscript p. 295.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
