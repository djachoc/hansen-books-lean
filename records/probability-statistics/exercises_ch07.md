<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch07.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 14 entries (14 Exercise); 14 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 7.1

**Depends on:** Definition 7.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.1** For the following sequences show $a _ {n} \rightarrow 0$ as $n \rightarrow \infty$.

(a) $a _ {n}=1 / n^{2}$.

(b) $a _ {n}=\frac{1}{n^{2}} \sin \left(\frac{\pi}{8} n\right)$.

(c) $a _ {n}=\sigma^{2} / n$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \in ℕ _ {\gt0}$ throughout, and in part (c) assume $\sigma^{2} \in ℝ$ is a fixed finite constant independent of $n$.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 606-612; manuscript p. 162.

---

### Exercise 7.2

**Depends on:** Definition 7.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.2** Does the sequence $a _ {n}=\sin \left(\frac{\pi}{2} n\right)$ converge?

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 614-614; manuscript p. 162.

---

### Exercise 7.3

**Depends on:** Definition 7.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.3** Assume that $a _ {n} \rightarrow 0$. Show that

(a) $a _ {n}^{1 / 2} \longrightarrow 0\left(\right.$ assume $\left.a _ {n} \geq 0\right)$.

(b) $\mathrm{a} _ {n}^{2} \longrightarrow 0$.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 616-620; manuscript p. 162.

---

### Exercise 7.4

**Depends on:** Definition 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.4** Consider a random variable $Z _ {n}$ with the probability distribution

$$
    Z _ {n}=\left\lbrace\begin{array}{cc}
    -n & \text { with probability } 1 / n \cr
    0 & \text { with probability } 1-2 / n \cr
    n & \text { with probability } 1 / n .
    \end{array}\right.
$$

(a) Does $Z _ {n} \rightarrow _ {p} 0$ as $n \rightarrow \infty$ ?

(b) Calculate $𝔼\left[Z _ {n}\right]$.

(c) Calculate $\mathop{\mathrm{var}}\nolimits\left[Z _ {n}\right]$.

(d) Now suppose the distribution is

$$
    Z _ {n}=\left\lbrace\begin{array}{lr}
    0 & \text { with probability } 1-1 / n \cr
    n & \text { with probability } 1 / n .
    \end{array}\right.
$$

Calculate $𝔼\left[Z _ {n}\right]$.

(e) Conclude that $Z _ {n} \rightarrow _ {p} 0$ as $n \rightarrow \infty$ and $𝔼\left[Z _ {n}\right] \rightarrow 0$ are unrelated.

**Note (addendum).** Mathematical completion (problem hypotheses): In the first display (parts (a)–(c)), assume $n \ge 2$ so that the atom probability $1 - 2 / n \ge 0$ is non-negative (in part (d), $n \ge 1$ suffices). In part (e), 'unrelated' means logical independence across sequences of integrable random variables: neither $Z _ {n} \xrightarrow{p} 0 \implies 𝔼[Z _ {n}] \to 0$ nor $𝔼[Z _ {n}] \to 0 \implies Z _ {n} \xrightarrow{p} 0$ holds in general.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 622-649; manuscript p. 162-163.

---

### Exercise 7.5

**Depends on:** Definition 7.2, Definition 6.12

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.5** Find the probability limits (if they exist) of the following sequences of random variables

(a) $Z _ {n} \sim U[0,1 / n]$.

(b) $Z _ {n} \sim \mathop{\mathrm{Bernoulli}}\nolimits\left(p _ {n}\right)$ with $p _ {n}=1-1 / n$.

(c) $Z _ {n} \sim \mathop{\mathrm{Poisson}}\nolimits\left(\lambda _ {n}\right)$ with $\lambda _ {n}=1 / n$.

(d) $Z _ {n} \sim \mathop{\mathrm{exponential}}\nolimits\left(\lambda _ {n}\right)$ with $\lambda _ {n}=1 / n$.

(e) $Z _ {n} \sim \mathop{\mathrm{Pareto}}\nolimits\left(\alpha _ {n}, \beta\right)$ with $\beta=1$ and $\alpha _ {n}=n$.

(f) $Z _ {n} \sim \mathop{\mathrm{gamma}}\nolimits\left(\alpha _ {n}, \beta _ {n}\right)$ with $\alpha _ {n}=n$ and $\beta _ {n}=n$.

(g) $Z _ {n}=X _ {n} / n$ with $X _ {n} \sim \mathop{\mathrm{binomial}}\nolimits(n, p)$.

(h) $Z _ {n}$ has mean $\mu$ and variance $a / n^{r}$ for $a\gt0$ and $r\gt0$.

(i) $Z _ {n}=X _ {(n)}$, the $n^{t h}$ order statistic when $X \sim U[0,1]$.

(j) $Z _ {n}=X _ {n} / n$ where $X _ {n} \sim \chi _ {n}^{2}$.

(k) $Z _ {n}=1 / X _ {n}$ where $X _ {n} \sim \chi _ {n}^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Follow Chapter 3's parameterizations throughout ($n \in ℕ _ {\gt0}$): in part (d), `Definition (3.9 exponential distribution)` uses scale parameter $\lambda _ {n} \gt 0$ with density $\lambda _ {n}^{-1}\exp(-x / \lambda _ {n})$ on $[0, \infty)$; in part (e), `Definition (3.21 Pareto distribution)` has density $\alpha _ {n}\beta^{\alpha _ {n}}x^{-\alpha _ {n}-1}$ on $[\beta, \infty)$; and in part (f), `Definition (3.17 gamma distribution)` uses rate parameter $\beta _ {n} \gt 0$ with density $\frac{\beta _ {n}^{\alpha _ {n}}}{\Gamma(\alpha _ {n})}x^{\alpha _ {n}-1}\exp(-\beta _ {n}x)$ on $[0, \infty)$. Assume $p \in [0, 1]$ is fixed in part (g), $\mu \in ℝ$ is fixed with $𝔼[Z _ {n}^{2}] \lt \infty$ in part (h), $\lbrace X _ {1}, \dots, X _ {n}\rbrace$ is an i.i.d. random sample from $U[0, 1]$ in part (i) (completing `Definition 6.12`), and ${1} / 0 := 0$ on the null event $\lbrace X _ {n} = 0\rbrace$ in part (k) under `Definition (3.16 chi-square distribution)`.

**Note.** The distribution names and their parameterizations follow Chapter 3. Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 651-673; manuscript p. 163.

---

### Exercise 7.6

**Depends on:** Theorem 7.4, Theorem 7.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.6** Take a random sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$. Which of the following statistics converge in probability by the weak law of large numbers and continuous mapping theorem? For each, which moments are needed to exist?

(a) $\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2}$.

(b) $\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{3}$.

(c) $\max _ {i \leq n} X _ {i}$.

(d) $\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2}-\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i}\right)^{2}$.

(e) $\frac{\sum _ {i=1}^{n} X _ {i}^{2}}{\sum _ {i=1}^{n} X _ {i}}$ assuming $𝔼[X]\gt0$.

(f) $\mathbb{1}\left\lbrace\frac{1}{n} \sum _ {i=1}^{n} X _ {i}\gt0\right\rbrace$.

(g) $\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\lbrace X _ {1}, \dots, X _ {n}\rbrace$ is an i.i.d. random sample (`Definition 6.2`), in part (g) assume $\lbrace(X _ {1}, Y _ {1})^{\prime}, \dots, (X _ {n}, Y _ {n})^{\prime}\rbrace$ is an i.i.d. bivariate random sample in $ℝ^{2}$ with generic copy $(X, Y)^{\prime}$, and in part (e) adopt a measurable zero-denominator convention (such as $a / 0 := 0$) on the finite-sample event $\lbrace\sum _ {i=1}^{n} X _ {i} = 0\rbrace$.

**Note.** Part (g) introduces Yᵢ as the second factor in the sample cross moment. The opening sentence specifies a random sample only for X. Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 675-689; manuscript p. 163-164.

---

### Exercise 7.7

**Depends on:** Definition 7.2, Theorem 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.7** A weighted sample mean takes the form $\bar{X} _ {n}^{\ast}=\frac{1}{n} \sum _ {i=1}^{n} w _ {i} X _ {i}$ for some non-negative constants $w _ {i}$ satisfying $\frac{1}{n} \sum _ {i=1}^{n} w _ {i}=1$. Assume $X _ {i}$ is i.i.d.

(a) Show that $\bar{X} _ {n}^{\ast}$ is unbiased for $\mu=𝔼[X]$.

(b) Calculate var $\left[\bar{X} _ {n}^{\ast}\right]$.

(c) Show that a sufficient condition for $\bar{X} _ {n}^{\ast} \xrightarrow[p]{ } \mu$ is that $n^{-2} \sum _ {i=1}^{n} w _ {i}^{2} \rightarrow 0$.

(d) Show that a sufficient condition for the condition in part 3 is $\max _ {i \leq n} w _ {i} \rightarrow 0$ as $n \rightarrow \infty$.

**Note (addendum).** Part (d) asks for max\_{i ≤ n} w_i → 0 as a sufficient condition for the condition in “part 3” (that is, part (c)). The weights are non-negative and average one, so their maximum is at least one and cannot tend to zero; the condition that works is max\_{i ≤ n} w_i / n → 0.

**Note (addendum).** Mathematical completion (problem hypotheses): Allow the non-negative weights to form a triangular array $(w _ {n,i}) _ {1 \le i \le n}$ satisfying $n^{-1}\sum _ {i=1}^{n} w _ {n,i} = 1$ for each $n \ge 1$ (if a single sequence $(w _ {i}) _ {i \ge 1}$ independent of $n$ satisfied $n^{-1}\sum _ {i=1}^{n} w _ {i} = 1$ for every $n \ge 1$, subtracting consecutive sums $\sum _ {i=1}^{n} w _ {i} = n$ would force $w _ {i} = 1$ for all $i \ge 1$). Assume $𝔼\vert X _ {1}\vert \lt \infty$ in part (a) so $\mu = 𝔼[X _ {1}]$ is finite, and assume $𝔼[X _ {1}^{2}] \lt \infty$ (finite population variance $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[X _ {1}] \lt \infty$) in parts (b) and (c).

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 691-699; manuscript p. 164.

---

### Exercise 7.8

**Depends on:** Definition 7.3, Theorem 7.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.8** Take a random sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ and randomly split the sample into two equal sub-samples 1 and 2. (For simplicity assume $n$ is even.) Let $\bar{X} _ {1 n}$ and $\bar{X} _ {2 n}$ the sub-sample averages. Are $\bar{X} _ {1 n}$ and $\bar{X} _ {2 n}$ consistent for the mean $\mu=𝔼[X]$ ? (Show this.)

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼\vert X\vert \lt \infty$ so $\mu = 𝔼[X] \in ℝ$ exists, $n = 2m$ ($m \ge 1$, $m \to \infty$), $\lbrace X _ {1}, \dots, X _ {n}\rbrace$ are i.i.d. copies of $X$, and the random partition of $\lbrace1, \dots, 2m\rbrace$ into two equal subsets of size $m$ is independent of $(X _ {1}, \dots, X _ {2m})$.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 701-701; manuscript p. 164.

---

### Exercise 7.9

**Depends on:** Definition 7.3, Theorem 7.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.9** Show that the bias-corrected variance estimator $s^{2}$ is consistent for the population variance $\sigma^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\lbrace X _ {1}, \dots, X _ {n}\rbrace$ is an i.i.d. random sample with $n \ge 2$ and $𝔼[X _ {1}^{2}] \lt \infty$, where $s^{2} = (n - 1)^{-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2}$ as in `Definition (6.13 bias-corrected variance estimator)`.

**Note.** Section 6.13 defines the bias-corrected sample variance s². Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 703-703; manuscript p. 164.

---

### Exercise 7.10

**Depends on:** Theorem 7.7, Definition 6.11

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.10** Find the probability limit for the standard error $s\left(\bar{X} _ {n}\right)=s / \sqrt{n}$ for the sample mean.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\lbrace X _ {1}, \dots, X _ {n}\rbrace$ is an i.i.d. random sample with $n \ge 2$ and $𝔼[X _ {1}^{2}] \lt \infty$, where $s = \sqrt{s^{2}}$ is the square root of `Definition (6.13 bias-corrected variance estimator)`.

**Note.** Section 6.13 defines the bias-corrected sample variance s². Section 6.14 gives the standard error of the mean. Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 705-705; manuscript p. 164.

---

### Exercise 7.11

**Depends on:** Theorem 7.4, Theorem 7.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.11** Take a random sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ where $X\gt0$ and $𝔼\vert\log X\vert\lt\infty$. Consider the sample geometric mean

$$
    \widehat{\mu}=\left(\prod _ {i=1}^{n} X _ {i}\right)^{1 / n}
$$

and population geometric mean

$$
    \mu=\exp (𝔼[\log X]) .
$$

Show that $\widehat{\mu} \rightarrow _ {p} \mu$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\lbrace X _ {1}, \dots, X _ {n}\rbrace$ ($n \in ℕ _ {\gt0}$) are i.i.d. copies of $X$ (`Definition 6.2`) satisfying $ℙ[X \gt 0] = 1$ so that $\prod _ {i=1}^{n} X _ {i} \gt 0$ and $\log X _ {i} \in ℝ$ almost surely.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 707-719; manuscript p. 164.

---

### Exercise 7.12

**Depends on:** Theorem 7.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.12** Take a random variable $Z$ such that $𝔼[Z]=0$ and $\mathop{\mathrm{var}}\nolimits[Z]=1$. Use Chebyshev's inequality (Theorem 7.1) to find a $\delta$ such that $ℙ[\vert Z\vert\gt\delta] \leq 0.05$. Contrast this with the exact $\delta$ which solves $ℙ[\vert Z\vert\gt\delta]=0.05$ when $Z \sim \mathrm{\nobreakspace N}(0,1)$. Comment on the difference.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume ${\delta \gt 0}$, and in the Chebyshev part take the smallest ${\delta \gt 0}$ guaranteed by the upper bound in `Theorem 7.1` so that the comparison with the unique positive solution of $ℙ[\vert Z\vert \gt \delta] = 0.05$ under $Z \sim \mathrm{N}(0, 1)$ is uniquely defined.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 721-721; manuscript p. 164.

---

### Exercise 7.13

**Depends on:** Definition 7.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.13** Suppose $Z _ {n} \xrightarrow[p]{ } c$ as $n \rightarrow \infty$. Show that $Z _ {n}^{2} \xrightarrow[p]{ } c^{2}$ as $n \rightarrow \infty$ using the definition of convergence in probability but not appealing to the CMT.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 723-723; manuscript p. 164.

---

### Exercise 7.14

**Depends on:** Theorem 7.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.14** What does the WLLN imply about sample statistics (sample means and variances) calculated on very large samples, such as an administrative database or a census?.

**Note.** Section 7.15 Exercises. Source passage: Ch_07/Ch_07.md, lines 725-725; manuscript p. 164.
