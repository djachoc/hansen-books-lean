<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch07.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 14 entries (14 Exercise); 14 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 7.1

**Depends on:** Definition 7.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.1** For the following sequences show $a_{n} \rightarrow 0$ as $n \rightarrow \infty$.

(a) $a_{n}=1 / n^{2}$.

(b) $a_{n}=\frac{1}{n^{2}} \sin \left(\frac{\pi}{8} n\right)$.

(c) $a_{n}=\sigma^{2} / n$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \in \mathbb{N}_{>0}$ throughout, and in part (c) assume $\sigma^{2} \in \mathbb{R}$ is a fixed finite constant independent of $n$.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 606-612; manuscript p. 162.

---

### Exercise 7.2

**Depends on:** Definition 7.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.2** Does the sequence $a_{n}=\sin \left(\frac{\pi}{2} n\right)$ converge?

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 614-614; manuscript p. 162.

---

### Exercise 7.3

**Depends on:** Definition 7.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.3** Assume that $a_{n} \rightarrow 0$. Show that

(a) $a_{n}^{1 / 2} \longrightarrow 0\left(\right.$ assume $\left.a_{n} \geq 0\right)$.

(b) $\mathrm{a}_{n}^{2} \longrightarrow 0$.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 616-620; manuscript p. 162.

---

### Exercise 7.4

**Depends on:** Definition 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.4** Consider a random variable $Z_{n}$ with the probability distribution

$$
Z_{n}=\left\{\begin{array}{cc}
-n & \text { with probability } 1 / n \\
0 & \text { with probability } 1-2 / n \\
n & \text { with probability } 1 / n .
\end{array}\right.
$$

(a) Does $Z_{n} \rightarrow_{p} 0$ as $n \rightarrow \infty$ ?

(b) Calculate $\mathbb{E}\left[Z_{n}\right]$.

(c) Calculate $\operatorname{var}\left[Z_{n}\right]$.

(d) Now suppose the distribution is

$$
Z_{n}=\left\{\begin{array}{lr}
0 & \text { with probability } 1-1 / n \\
n & \text { with probability } 1 / n .
\end{array}\right.
$$

Calculate $\mathbb{E}\left[Z_{n}\right]$.

(e) Conclude that $Z_{n} \rightarrow_{p} 0$ as $n \rightarrow \infty$ and $\mathbb{E}\left[Z_{n}\right] \rightarrow 0$ are unrelated.

**Note (addendum).** Mathematical completion (problem hypotheses): In the first display (parts (a)–(c)), assume $n \ge 2$ so that the atom probability $1 - 2 / n \ge 0$ is non-negative (in part (d), $n \ge 1$ suffices). In part (e), 'unrelated' means logical independence across sequences of integrable random variables: neither $Z_{n} \xrightarrow{p} 0 \implies \mathbb{E}[Z_{n}] \to 0$ nor $\mathbb{E}[Z_{n}] \to 0 \implies Z_{n} \xrightarrow{p} 0$ holds in general.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 622-649; manuscript p. 162-163.

---

### Exercise 7.5

**Depends on:** Definition 7.2, Definition 6.12

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.5** Find the probability limits (if they exist) of the following sequences of random variables

(a) $Z_{n} \sim U[0,1 / n]$.

(b) $Z_{n} \sim \operatorname{Bernoulli}\left(p_{n}\right)$ with $p_{n}=1-1 / n$.

(c) $Z_{n} \sim \operatorname{Poisson}\left(\lambda_{n}\right)$ with $\lambda_{n}=1 / n$.

(d) $Z_{n} \sim \operatorname{exponential}\left(\lambda_{n}\right)$ with $\lambda_{n}=1 / n$.

(e) $Z_{n} \sim \operatorname{Pareto}\left(\alpha_{n}, \beta\right)$ with $\beta=1$ and $\alpha_{n}=n$.

(f) $Z_{n} \sim \operatorname{gamma}\left(\alpha_{n}, \beta_{n}\right)$ with $\alpha_{n}=n$ and $\beta_{n}=n$.

(g) $Z_{n}=X_{n} / n$ with $X_{n} \sim \operatorname{binomial}(n, p)$.

(h) $Z_{n}$ has mean $\mu$ and variance $a / n^{r}$ for $a>0$ and $r>0$.

(i) $Z_{n}=X_{(n)}$, the $n^{th}$ order statistic when $X \sim U[0,1]$.

(j) $Z_{n}=X_{n} / n$ where $X_{n} \sim \chi_{n}^{2}$.

(k) $Z_{n}=1 / X_{n}$ where $X_{n} \sim \chi_{n}^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Follow Chapter 3's parameterizations throughout ($n \in \mathbb{N}_{>0}$): in part (d), `Definition (3.9 exponential distribution)` uses scale parameter $\lambda_{n} > 0$ with density $\lambda_{n}^{-1}\exp(-x / \lambda_{n})$ on $[0, \infty)$; in part (e), `Definition (3.21 Pareto distribution)` has density $\alpha_{n}\beta^{\alpha_{n}}x^{-\alpha_{n}-1}$ on $[\beta, \infty)$; and in part (f), `Definition (3.17 gamma distribution)` uses rate parameter $\beta_{n} > 0$ with density $\frac{\beta_{n}^{\alpha_{n}}}{\Gamma(\alpha_{n})}x^{\alpha_{n}-1}\exp(-\beta_{n}x)$ on $[0, \infty)$. Assume $p \in [0, 1]$ is fixed in part (g), $\mu \in \mathbb{R}$ is fixed with $\mathbb{E}[Z_{n}^{2}] < \infty$ in part (h), $\{X_{1}, \dots, X_{n}\}$ is an i.i.d. random sample from $U[0, 1]$ in part (i) (completing `Definition 6.12`), and $1 / 0 := 0$ on the null event $\{X_{n} = 0\}$ in part (k) under `Definition (3.16 chi-square distribution)`.

**Note.** The distribution names and their parameterizations follow Chapter 3. Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 651-673; manuscript p. 163.

---

### Exercise 7.6

**Depends on:** Theorem 7.4, Theorem 7.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.6** Take a random sample $\left\{X_{1}, \ldots, X_{n}\right\}$. Which of the following statistics converge in probability by the weak law of large numbers and continuous mapping theorem? For each, which moments are needed to exist?

(a) $\frac{1}{n} \sum_{i=1}^{n} X_{i}^{2}$.

(b) $\frac{1}{n} \sum_{i=1}^{n} X_{i}^{3}$.

(c) $\max _{i \leq n} X_{i}$.

(d) $\frac{1}{n} \sum_{i=1}^{n} X_{i}^{2}-\left(\frac{1}{n} \sum_{i=1}^{n} X_{i}\right)^{2}$.

(e) $\frac{\sum_{i=1}^{n} X_{i}^{2}}{\sum_{i=1}^{n} X_{i}}$ assuming $\mathbb{E}[X]>0$.

(f) $\mathbb{1}\left\{\frac{1}{n} \sum_{i=1}^{n} X_{i}>0\right\}$.

(g) $\frac{1}{n} \sum_{i=1}^{n} X_{i} Y_{i}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\{X_{1}, \dots, X_{n}\}$ is an i.i.d. random sample (`Definition 6.2`), in part (g) assume $\{(X_{1}, Y_{1})^{\prime}, \dots, (X_{n}, Y_{n})^{\prime}\}$ is an i.i.d. bivariate random sample in $\mathbb{R}^{2}$ with generic copy $(X, Y)^{\prime}$, and in part (e) adopt a measurable zero-denominator convention (such as $a / 0 := 0$) on the finite-sample event $\{\sum_{i=1}^{n} X_{i} = 0\}$.

**Note.** Part (g) introduces Yᵢ as the second factor in the sample cross moment. The opening sentence specifies a random sample only for X. Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 675-689; manuscript p. 163-164.

---

### Exercise 7.7

**Depends on:** Definition 7.2, Theorem 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.7** A weighted sample mean takes the form $\bar{X}_{n}^{*}=\frac{1}{n} \sum_{i=1}^{n} w_{i} X_{i}$ for some non-negative constants $w_{i}$ satisfying $\frac{1}{n} \sum_{i=1}^{n} w_{i}=1$. Assume $X_{i}$ is i.i.d.

(a) Show that $\bar{X}_{n}^{*}$ is unbiased for $\mu=\mathbb{E}[X]$.

(b) Calculate var $\left[\bar{X}_{n}^{*}\right]$.

(c) Show that a sufficient condition for $\bar{X}_{n}^{*} \xrightarrow[p]{ } \mu$ is that $n^{-2} \sum_{i=1}^{n} w_{i}^{2} \rightarrow 0$.

(d) Show that a sufficient condition for the condition in part 3 is $\max _{i \leq n} w_{i} \rightarrow 0$ as $n \rightarrow \infty$.

**Note (addendum).** Part (d) asks for max_{i ≤ n} w_i → 0 as a sufficient condition for the condition in “part 3” (that is, part (c)). The weights are non-negative and average one, so their maximum is at least one and cannot tend to zero; the condition that works is max_{i ≤ n} w_i / n → 0.

**Note (addendum).** Mathematical completion (problem hypotheses): Allow the non-negative weights to form a triangular array $(w_{n,i})_{1 \le i \le n}$ satisfying $n^{-1}\sum_{i=1}^{n} w_{n,i} = 1$ for each $n \ge 1$ (if a single sequence $(w_{i})_{i \ge 1}$ independent of $n$ satisfied $n^{-1}\sum_{i=1}^{n} w_{i} = 1$ for every $n \ge 1$, subtracting consecutive sums $\sum_{i=1}^{n} w_{i} = n$ would force $w_{i} = 1$ for all $i \ge 1$). Assume $\mathbb{E}|X_{1}| < \infty$ in part (a) so $\mu = \mathbb{E}[X_{1}]$ is finite, and assume $\mathbb{E}[X_{1}^{2}] < \infty$ (finite population variance $\sigma^{2} = \operatorname{var}[X_{1}] < \infty$) in parts (b) and (c).

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 691-699; manuscript p. 164.

---

### Exercise 7.8

**Depends on:** Definition 7.3, Theorem 7.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.8** Take a random sample $\left\{X_{1}, \ldots, X_{n}\right\}$ and randomly split the sample into two equal sub-samples 1 and 2. (For simplicity assume $n$ is even.) Let $\bar{X}_{1 n}$ and $\bar{X}_{2 n}$ the sub-sample averages. Are $\bar{X}_{1 n}$ and $\bar{X}_{2 n}$ consistent for the mean $\mu=\mathbb{E}[X]$ ? (Show this.)

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}|X| < \infty$ so $\mu = \mathbb{E}[X] \in \mathbb{R}$ exists, $n = 2m$ ($m \ge 1$, $m \to \infty$), $\{X_{1}, \dots, X_{n}\}$ are i.i.d. copies of $X$, and the random partition of $\{1, \dots, 2m\}$ into two equal subsets of size $m$ is independent of $(X_{1}, \dots, X_{2m})$.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 701-701; manuscript p. 164.

---

### Exercise 7.9

**Depends on:** Definition 7.3, Theorem 7.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.9** Show that the bias-corrected variance estimator $s^{2}$ is consistent for the population variance $\sigma^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\{X_{1}, \dots, X_{n}\}$ is an i.i.d. random sample with $n \ge 2$ and $\mathbb{E}[X_{1}^{2}] < \infty$, where $s^{2} = (n - 1)^{-1}\sum_{i=1}^{n}(X_{i} - \bar{X}_{n})^{2}$ as in `Definition (6.13 bias-corrected variance estimator)`.

**Note.** Section 6.13 defines the bias-corrected sample variance s². Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 703-703; manuscript p. 164.

---

### Exercise 7.10

**Depends on:** Theorem 7.7, Definition 6.11

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.10** Find the probability limit for the standard error $s\left(\bar{X}_{n}\right)=s / \sqrt{n}$ for the sample mean.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\{X_{1}, \dots, X_{n}\}$ is an i.i.d. random sample with $n \ge 2$ and $\mathbb{E}[X_{1}^{2}] < \infty$, where $s = \sqrt{s^{2}}$ is the square root of `Definition (6.13 bias-corrected variance estimator)`.

**Note.** Section 6.13 defines the bias-corrected sample variance s². Section 6.14 gives the standard error of the mean. Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 705-705; manuscript p. 164.

---

### Exercise 7.11

**Depends on:** Theorem 7.4, Theorem 7.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.11** Take a random sample $\left\{X_{1}, \ldots, X_{n}\right\}$ where $X>0$ and $\mathbb{E}|\log X|<\infty$. Consider the sample geometric mean

$$
\widehat{\mu}=\left(\prod_{i=1}^{n} X_{i}\right)^{1 / n}
$$

and population geometric mean

$$
\mu=\exp (\mathbb{E}[\log X]) .
$$

Show that $\widehat{\mu} \rightarrow_{p} \mu$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\{X_{1}, \dots, X_{n}\}$ ($n \in \mathbb{N}_{>0}$) are i.i.d. copies of $X$ (`Definition 6.2`) satisfying $\mathbb{P}[X > 0] = 1$ so that $\prod_{i=1}^{n} X_{i} > 0$ and $\log X_{i} \in \mathbb{R}$ almost surely.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 707-719; manuscript p. 164.

---

### Exercise 7.12

**Depends on:** Theorem 7.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.12** Take a random variable $Z$ such that $\mathbb{E}[Z]=0$ and $\operatorname{var}[Z]=1$. Use Chebyshev's inequality (Theorem 7.1) to find a $\delta$ such that $\mathbb{P}[|Z|>\delta] \leq 0.05$. Contrast this with the exact $\delta$ which solves $\mathbb{P}[|Z|>\delta]=0.05$ when $Z \sim \mathrm{~N}(0,1)$. Comment on the difference.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\delta > 0$, and in the Chebyshev part take the smallest $\delta > 0$ guaranteed by the upper bound in `Theorem 7.1` so that the comparison with the unique positive solution of $\mathbb{P}[|Z| > \delta] = 0.05$ under $Z \sim \mathrm{N}(0, 1)$ is uniquely defined.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 721-721; manuscript p. 164.

---

### Exercise 7.13

**Depends on:** Definition 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.13** Suppose $Z_{n} \xrightarrow[p]{ } c$ as $n \rightarrow \infty$. Show that $Z_{n}^{2} \xrightarrow[p]{ } c^{2}$ as $n \rightarrow \infty$ using the definition of convergence in probability but not appealing to the CMT.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 723-723; manuscript p. 164.

---

### Exercise 7.14

**Depends on:** Theorem 7.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.14** What does the WLLN imply about sample statistics (sample means and variances) calculated on very large samples, such as an administrative database or a census?.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 725-725; manuscript p. 164.
