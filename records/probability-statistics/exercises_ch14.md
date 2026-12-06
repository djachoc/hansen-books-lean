<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch14.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 12 entries (12 Exercise); 12 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 14.1

**Depends on:** Result (14.6 interval for an asymptotically normal t-ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.1** You have the point estimate $\widehat{\theta}=2.45$ and standard error $s(\widehat{\theta})=0.14$.

(a) Calculate a 95\% asymptotic confidence interval.

(b) Calculate a 90\% asymptotic confidence interval.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the point estimate and standard error arise from an estimator sequence satisfying $s(\widehat{\theta}) \gt 0$ and $(\widehat{\theta} - \theta)/s(\widehat{\theta}) \xrightarrow{d} \mathrm{N}(0, 1)$ as $n \to \infty$ (`Result (14.6 interval for an asymptotically normal t-ratio)`), and compute both intervals using the normal-based quantile formula (14.2) (rather than the rule-of-thumb approximation (14.1) in part (a) or the Student interval (14.3) with unspecified degrees of freedom).

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 330-334; manuscript p. 303.

---

### Exercise 14.2

**Depends on:** Result (14.6 interval for an asymptotically normal t-ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.2** You have the point estimate $\widehat{\theta}=-1.73$ and standard error $s(\widehat{\theta})=0.84$.

(a) Calculate a 95\% asymptotic confidence interval.

(b) Calculate a 90\% asymptotic confidence interval.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $s(\widehat{\theta}) \gt 0$ and $(\widehat{\theta} - \theta)/s(\widehat{\theta}) \xrightarrow{d} \mathrm{N}(0, 1)$ as $n \to \infty$ (`Result (14.6 interval for an asymptotically normal t-ratio)`), and use the normal-based quantile interval (14.2) in both parts.

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 336-340; manuscript p. 303.

---

### Exercise 14.3

**Depends on:** Result (14.6 interval for an asymptotically normal t-ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.3** You have two independent samples with estimates and standard errors $\widehat{\theta} _ {1}=1.4, s\left(\widehat{\theta} _ {1}\right)=0.2, \widehat{\theta} _ {2}=0.7, s\left(\widehat{\theta} _ {2}\right)=0.3$. You are interested in the difference $\beta=\theta _ {1}-\theta _ {2}$.

(a) Find $\widehat{\beta}$.

(b) Find a standard error $s(\widehat{\beta})$.

(c) Calculate a 95\% asymptotic confidence interval for $\beta$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume that as the two sample sizes $n _ {1}, n _ {2} \to \infty$, the two samples are mutually independent and for each $j \in \lbrace1, 2\rbrace$ there exists a deterministic scale sequence $\sigma _ {j, n _ {j}} \gt 0$ such that $(\widehat{\theta} _ {j} - \theta _ {j})/\sigma _ {j, n _ {j}} \xrightarrow{d} \mathrm{N}(0, 1)$, $s(\widehat{\theta} _ {j})/\sigma _ {j, n _ {j}} \xrightarrow{p} 1$, and $\sigma _ {1, n _ {1}}/\sqrt{\sigma _ {1, n _ {1}}^{2} + \sigma _ {2, n _ {2}}^{2}}$ converges (or exploit subsequence compactness in $[0, 1]$ so the pooled studentized difference converges to $\mathrm{N}(0, 1)$ along every subsequence without assuming balanced sample-size rates), and use the normal-based interval (14.2) in part (c).

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 342-348; manuscript p. 303.

---

### Exercise 14.4

**Depends on:** Result (14.6 interval for an asymptotically normal t-ratio), Theorem 8.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.4** You have the point estimate $\widehat{\theta}=0.45$ and standard error $s(\widehat{\theta})=0.28$. You are interested in $\beta=\exp (\theta)$.

(a) Find $\widehat{\beta}$.

(b) Use the Delta method to find a standard error $s(\widehat{\beta})$.

(c) Use the above to calculate a 95\% asymptotic confidence interval for $\beta$.

(d) Calculate a 95\% asymptotic confidence interval $[L, U]$ for the orginal parameter $\theta$. Calculate a 95\% asymptotic confidence interval for $\beta$ as $[\exp (L), \exp (U)]$. Can you explain why this is a valid choice? Compare this interval with your answer in (c).

**Note (addendum).** Mathematical completion (problem hypotheses): For the Delta method (`Theorem 8.8`; van der Vaart (1998, Theorem 3.1)) and studentization (`Result (14.6 interval for an asymptotically normal t-ratio)`) to apply as $n \to \infty$, assume $\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} \mathrm{N}(0, V)$ for some $V \gt 0$ and $\sqrt{n}\thinspace s(\widehat{\theta}) \xrightarrow{p} \sqrt{V}$ (so in particular $\widehat{\theta} \xrightarrow{p} \theta$ and $s(\widehat{\theta}) \xrightarrow{p} 0$ with $ℙ[s(\widehat{\theta}) \gt 0] \to 1$), and use the normal-based quantile formula (14.2) for the $95{\char"25}$ asymptotic confidence intervals.

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 350-358; manuscript p. 303.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Exercise 14.5

**Depends on:** Result (14.6 interval for an asymptotically normal t-ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.5** To estimate a variance $\sigma^{2}$ you have an estimate $\widehat{\sigma}^{2}=10$ with standard error $s\left(\widehat{\sigma}^{2}\right)=7$.

(a) Construct the standard 95\% asymptotic confidence interval for $\sigma^{2}$.

(b) Is there a problem? Explain the difficulty.

(c) Can a similar problem arise for estimation of a probability $p$?

**Note (addendum).** Mathematical completion (problem hypotheses): In part (a), interpret 'the standard $95{\char"25}$ asymptotic confidence interval' as the unrestricted normal-based interval (14.2) constructed under $(\widehat{\sigma}^{2} - \sigma^{2})/s(\widehat{\sigma}^{2}) \xrightarrow{d} \mathrm{N}(0, 1)$ (which for a sample variance of i.i.d. observations requires $\sigma^{2} \gt 0$, $𝔼[X^{4}] \lt \infty$, and $\mathop{\mathrm{var}}\nolimits[(X - \mu)^{2}] \gt 0$), and in part (c) take $p \in (0, 1)$ to be a probability parameter constrained to the parameter space $[0, 1]$.

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 360-366; manuscript p. 303.

---

### Exercise 14.6

**Depends on:** Definition 14.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.6** A confidence interval for the mean of a variable $X$ is $[L, U]$. You decide to rescale your data, so set $Y=X / 1000$. Find the confidence interval for the mean of $Y$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼\vert X\vert \lt \infty$ so that the population expectations $𝔼[X]$ and $𝔼[Y]$ exist and are finite, and assume $[L, U]$ is a $1 - \alpha$ confidence interval (`Definition 14.3`, with measurable statistics satisfying $L \le U$ almost surely) for $𝔼[X]$.

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 368-368; manuscript p. 303.

---

### Exercise 14.7

**Depends on:** Definition 14.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.7** A friend suggests the following confidence interval for $\theta$. They draw a random number $U \sim U[0,1]$ and set

$$
    C=\left\lbrace\begin{array}{lll}
    ℝ & \text { if } & \mathrm{U} \leq 0.95 \cr
    \varnothing & \text { if } & U\gt0.05
    \end{array}\right\rbrace
$$

(a) What is the coverage probability of $C$?

(b) Is $C$ a good choice for a confidence interval? Explain.

**Note (printed slip).** The second case of the display is printed as $U\gt0.05$, which overlaps the first case $U\leq 0.95$, so that both sets are assigned when $0.05 \lt U \leq 0.95$. Read $U\gt0.95$, the complement of the first case.

**Note (addendum).** Mathematical completion (problem hypotheses): Complementing the printed-slip correction ($U \gt 0.95$ in the second branch), assume $\theta \in ℝ$ and $U \sim \mathop{\mathrm{Uniform}}\nolimits[0, 1]$ is an auxiliary random variable defined on the underlying probability space (`hansen_2022_econometrics :: Example (5.10 uninformative confidence interval)`); note that $C$ takes values in $\lbrace ℝ, \varnothing\rbrace$ rather than finite closed intervals $[L, U]$ as in `Definition 14.1`, so $C$ is formally a randomized confidence set evaluated via $ℙ[\theta \in C]$ in `Definition 14.2`.

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 370-381; manuscript p. 303-304.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Exercise 14.8

**Depends on:** Result (14.8 inversion of t-statistics)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.8** A colleague reports a 95\% confidence interval $[L, U]=[0.1,3.4]$ for $\theta$ and also states “The t-statistic for $\theta=0$ is insignificant at the 5\% level”. How do you interpret this? What could explain this situation?

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 383-383; manuscript p. 304.

---

### Exercise 14.9

**Depends on:** Definition (14.3 default 95 percent interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.9** Take the Bernoulli model with probability parameter $p$. Let $\widehat{p}=\bar{X} _ {n}$ from a random sample of size $n$.

(a) Find $s(\widehat{p})$ and a default 95\% confidence interval for $p$.

(b) Given $n$ what is the widest possible length of a default $95 {\char"25}$ interval?

(c) Find $n$ such that the length is less than 0.02.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. $\mathop{\mathrm{Bernoulli}}\nolimits(p)$ with $p \in (0, 1)$ and integer $n \ge 1$, form $s(\widehat{p})$ in `Definition 6.11` using the plug-in (maximum-likelihood) estimator of $\mathop{\mathrm{var}}\nolimits[\widehat{p}]$ (using the unbiased sample-variance divisor $n - 1$ would instead require $n \ge 2$), use the default rule (14.1) for the 'default $95{\char"25}$ confidence interval', and in parts (b)–(c) maximize interval length over continuous $\widehat{p} \in [0, 1]$ (for odd $n$, restricting $\widehat{p}$ to $\lbrace0, 1/n, \dots, 1\rbrace$ gives a slightly smaller finite-sample maximum) and find the smallest integer $n \ge 1$ achieving strict length ${\lt 0.02}$.

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 385-391; manuscript p. 304.

---

### Exercise 14.10

**Depends on:** Definition 14.2, Definition 14.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.10** Let $C=[L, U]$ be a $1-\alpha$ confidence interval for $\theta$. Consider $\beta=h(\theta)$ where $h(\theta)$ is monotonically increasing. Set $C _ {\beta}=[h(L), h(U)]$. Evaluate the converage probability of $C _ {\beta}$ for $\beta$. Is $C _ {\beta}$ a $1-\alpha$ confidence interval?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $h : I \to ℝ$ is defined on an interval $I \subseteq ℝ$ containing $\theta$ such that $ℙ[L \in I, \thinspace U \in I, \thinspace L \le U] = 1$, and read 'monotonically increasing' in the author's convention as strictly increasing on $I$ ($u \lt v \implies h(u) \lt h(v)$; under weak monotonicity $u \le v \implies h(u) \le h(v)$, constant segments of $h$ can alter exact coverage equality in `Definition 14.3`).

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 393-393; manuscript p. 304.

---

### Exercise 14.11

**Depends on:** Definition 14.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.11** If $C=[L, U]$ is a $1-\alpha$ confidence interval for $\sigma^{2}$ find a confidence interval for the standard deviation $\sigma$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\sigma = \sqrt{\sigma^{2}} \ge 0$ and $ℙ[0 \le L \le U] = 1$ so that $[L, U] \subseteq [0, \infty)$ almost surely (as in `Result (14.7 exact interval for a normal variance)`; if an unrestricted interval allows $L \lt 0$ or $U \lt 0$ with positive probability, endpoints must first be restricted to $[0, \infty){}$).

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 395-395; manuscript p. 304.

---

### Exercise 14.12

**Depends on:** Example (14.9 imprecise policy effect)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.12** You work in a government agency supervising job training programs. A research paper examines the effect of a specific job training program on hourly wages. The reported estimate of the effect (in U.S. dollars) is $\widehat{\theta}={\char"24} 0.50$ with a standard error of 1.20. Your supervisor concludes: “The effect is statistically insignificant. The program has no effect and should be cancelled.” Is your supervisor correct? What do you think is the correct interpretation?

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 397-397; manuscript p. 304.
