<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch08.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 11 entries (11 Exercise); 11 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 8.1

**Depends on:** Theorem 8.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.1** Let $X$ be distributed Bernoulli $ℙ[X=1]=p$ and $ℙ[X=0]=1-p$.

(a) Show that $p=𝔼[X]$.

(b) Write down the moment estimator $\widehat{p}$ of $p$.

(c) Find $\mathop{\mathrm{var}}\nolimits[\widehat{p}]$.

(d) Find the asymptotic distribution of $\sqrt{n}(\widehat{p}-p)$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $p \in [0, 1]$ so the Bernoulli distribution is well-defined (with $p \in (0, 1)$ if a non-degenerate normal limit is intended in part (d)), and assume the sample $X _ 1, \dots, X _ n$ ($n \ge 1$) consists of i.i.d. copies of $X$.

**Note.** Section 8.16 assumes a sample of independent random variables with n observations. Section 8.16 Exercises. Source passage: Ch_08/Ch_08.md, lines 498-506; manuscript p. 176.

---

### Exercise 8.2

**Depends on:** Theorem 8.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.2** Find the moment estimator $\widehat{\mu} _ {2}^{\prime}$ of $\mu _ {2}^{\prime}=𝔼\left[X^{2}\right]$. Show that $\sqrt{n}\left(\widehat{\mu} _ {2}^{\prime}-\mu _ {2}^{\prime}\right) \underset{d}{\rightarrow} \mathrm{N}\left(0, v^{2}\right)$ for some $v^{2}$. Write $v^{2}$ as a function of the moments of $X$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ 1, \dots, X _ n$ ($n \ge 1$) are i.i.d. copies of $X$ with finite fourth moment $𝔼[X^4] \lt \infty$ so that $X^2$ has a finite variance and $v^2 \lt \infty$ exists (with $\mathop{\mathrm{var}}\nolimits[X^2] \gt 0$ if a non-degenerate normal limit is intended).

**Note.** Section 8.16 assumes a sample of independent random variables with n observations. Section 8.16 Exercises. Source passage: Ch_08/Ch_08.md, lines 508-508; manuscript p. 176.

---

### Exercise 8.3

**Depends on:** Theorem 8.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.3** Find the moment estimator $\widehat{\mu} _ {3}^{\prime}$ of $\mu _ {3}^{\prime}=𝔼\left[X^{3}\right]$ and show that $\sqrt{n}\left(\widehat{\mu} _ {3}^{\prime}-\mu _ {3}^{\prime}\right) \xrightarrow[d]{ } \mathrm{N}\left(0, v^{2}\right)$ for some $v^{2}$. Write $v^{2}$ as a function of the moments of $X$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ 1, \dots, X _ n$ ($n \ge 1$) are i.i.d. copies of $X$ with finite sixth moment $𝔼[X^6] \lt \infty$ so that $X^3$ has a finite variance and $v^2 \lt \infty$ exists (with $\mathop{\mathrm{var}}\nolimits[X^3] \gt 0$ if a non-degenerate normal limit is intended).

**Note.** Section 8.16 assumes a sample of independent random variables with n observations. Section 8.16 Exercises. Source passage: Ch_08/Ch_08.md, lines 510-510; manuscript p. 176.

---

### Exercise 8.4

**Depends on:** Theorem 8.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.4** Let $\mu _ {k}^{\prime}=𝔼\left[X^{k}\right]$ for some integer $k \geq 1$. Assume $𝔼\left[X^{2 k}\right]\lt\infty$.

(a) Write down the moment estimator $\widehat{\mu} _ {k}^{\prime}$ of $\mu _ {k}^{\prime}$.

(b) Find the asymptotic distribution of $\sqrt{n}\left(\widehat{\mu} _ {k}^{\prime}-\mu _ {k}^{\prime}\right)$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ 1, \dots, X _ n$ ($n \ge 1$) are i.i.d. copies of $X$ (Section 8.16's header states independence only; with $\mathop{\mathrm{var}}\nolimits[X^k] \gt 0$ if a non-degenerate normal limit is intended in part (b)).

**Note.** Section 8.16 assumes a sample of independent random variables with n observations. Section 8.16 Exercises. Source passage: Ch_08/Ch_08.md, lines 512-516; manuscript p. 176.

---

### Exercise 8.5

**Depends on:** Result (8.4 moments of the scaled sample mean), Definition (2.24 cumulants)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.5** Let $X$ have an exponential distribution with $\lambda=1$.

(a) Find the first four cumulants of the distribution of $X$.

(b) Use the expressions in Section 8.4 to calculate the third and fourth moments of $Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right)$ for $n=10, n=100, n=1000$.

(c) How large does $n$ be in order to for the third and fourth moments to be "close" to those of the normal approximation. (Use your judgment to assess closeness.)

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ 1, \dots, X _ n$ ($n \ge 1$) are i.i.d. copies of $X \sim \mathop{\mathrm{exponential}}\nolimits(1)$ with density $f(x) = e^{-x}\mathbb{1}\lbrace x \gt 0\rbrace$.

**Note.** Section 8.16 assumes a sample of independent random variables with n observations. Section 8.16 Exercises. Source passage: Ch_08/Ch_08.md, lines 518-524; manuscript p. 176.

---

### Exercise 8.6

**Depends on:** Theorem 8.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.6** Let $m _ {k}=\left(𝔼\vert X\vert^{k}\right)^{1 / k}$ for some integer $k \geq 1$.

(a) Write down an estimator $\widehat{m} _ {k}$ of $m _ {k}$.

(b) Find the asymptotic distribution of $\sqrt{n}\left(\widehat{m} _ {k}-m _ {k}\right)$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ 1, \dots, X _ n$ ($n \ge 1$) are i.i.d. copies of $X$, $𝔼\vert X\vert^{2k} \lt \infty$ so $\vert X\vert^k$ has a finite second moment, and (when $k \ge 2$) $m _ k \gt 0$, i.e., $ℙ(X \ne 0) \gt 0$, so that $u \mapsto u^{1/k}$ is continuously differentiable in an open neighborhood of $𝔼\vert X\vert^k \gt 0$.

**Note.** Section 8.16 assumes a sample of independent random variables with n observations. Section 8.16 Exercises. Source passage: Ch_08/Ch_08.md, lines 526-530; manuscript p. 176.

---

### Exercise 8.7

**Depends on:** Theorem 8.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.7** Assume $\sqrt{n}(\widehat{\theta}-\theta) \xrightarrow[d]{ } \mathrm{N}\left(0, v^{2}\right)$. Use the Delta Method to find the asymptotic distribution of the following statistics

(a) $\widehat{\theta}^{2}$.

(b) $\widehat{\theta}^{4}$.

(c) $\widehat{\theta}^{k}$.

(d) $\widehat{\theta}^{2}+\widehat{\theta}^{3}$

(e) $\frac{1}{1+\widehat{\theta}^{2}}$.

(f) $\frac{1}{1+\exp (-\widehat{\theta})}$.

**Note (addendum).** Mathematical completion (problem hypotheses): As in Section 8.10, interpret the asymptotic distribution of each statistic $h(\widehat{\theta})$ as that of the centered, $\sqrt{n}$-scaled quantity $\sqrt{n}(h(\widehat{\theta}) - h(\theta))$. In part (c), assume $k$ is a positive integer (or assume ${\theta \ne 0}$ if $k$ is a negative integer, and ${\theta \gt 0}$ if $k \in ℝ \setminus ℤ$ so $u \mapsto u^k$ is real-valued and continuously differentiable near $\theta$); obtaining a non-degenerate normal limit in any part additionally requires $v^2 \gt 0$ and $h^{\prime}(\theta) \ne 0$.

**Note.** Section 8.16 assumes a sample of independent random variables with n observations. Section 8.16 Exercises. Source passage: Ch_08/Ch_08.md, lines 532-544; manuscript p. 177.

---

### Exercise 8.8

**Depends on:** Theorem 8.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.8** Assume

$$
    \sqrt{n}\binom{\hat{\theta} _ {1}-\theta _ {1}}{\hat{\theta} _ {2}-\theta _ {2}} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma) \text {. }
$$

Use the Delta Method to find the asymptotic distribution of the following statistics

(a) $\widehat{\theta} _ {1} \widehat{\theta} _ {2}$.

(b) $\exp \left(\widehat{\theta} _ {1}+\widehat{\theta} _ {2}\right)$.

(c) If $\theta _ {2} \neq 0, \widehat{\theta} _ {1} / \widehat{\theta} _ {2}^{2}$.

(d) $\widehat{\theta} _ {1}^{3}+\widehat{\theta} _ {1} \widehat{\theta} _ {2}^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): As in Section 8.10, interpret the asymptotic distribution of each statistic $h(\widehat{\theta} _ 1, \widehat{\theta} _ 2)$ as that of the centered, $\sqrt{n}$-scaled quantity $\sqrt{n}(h(\widehat{\theta} _ 1, \widehat{\theta} _ 2) - h(\theta _ 1, \theta _ 2))$, with symmetric positive semidefinite $\boldsymbol{\Sigma} \ge 0$ (and $\nabla h(\theta _ 1, \theta _ 2)^{\prime}\boldsymbol{\Sigma}\nabla h(\theta _ 1, \theta _ 2) \gt 0$ if a non-degenerate normal limit is intended).

**Note.** Section 8.16 assumes a sample of independent random variables with n observations. Section 8.16 Exercises. Source passage: Ch_08/Ch_08.md, lines 546-560; manuscript p. 177.

---

### Exercise 8.9

**Depends on:** Theorem 8.6, Theorem 8.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.9** Suppose $\sqrt{n}(\widehat{\theta}-\theta) \xrightarrow[d]{ } \mathrm{N}\left(0, v^{2}\right)$ and set $\beta=\theta^{2}$ and $\widehat{\beta}=\widehat{\theta}^{2}$.

(a) Use the Delta Method to obtain an asymptotic distribution for $\sqrt{n}(\widehat{\beta}-\beta)$.

(b) Now suppose $\theta=0$. Describe what happens to the asymptotic distribution from the previous part.

(c) Improve on the previous answer. Under the assumption $\theta=0$, find the asymptotic distribution for $n \widehat{\beta}=n \widehat{\theta}^{2}$.

(d) Comment on the differences between the answers in parts 1 and 3.

**Note (printed slip).** Part (d) refers to "parts 1 and 3". The parts are lettered: read parts (a) and (c).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $v^2 \gt 0$ (and ${\theta \ne 0}$ in part (a) when contrasting the two asymptotic regimes in part (d)) so that the input limit $\mathrm{N}(0, v^2)$ and resulting non-zero-order limits are non-degenerate.

**Note.** Section 8.16 assumes a sample of independent random variables with n observations. Section 8.16 Exercises. Source passage: Ch_08/Ch_08.md, lines 562-570; manuscript p. 177.

---

### Exercise 8.10

**Depends on:** Definition 8.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.10** Let $X \sim U[0, b]$ and $M _ {n}=\max _ {i \leq n} X _ {i}$. Derive the asymptotic distribution using the following the steps.

(a) Calculate the distribution $F(x)$ of $U[0, b]$.

(b) Show

$$
    Z _ {n}=n\left(M _ {n}-b\right)=n\left(\max _ {1 \leq i \leq n} X _ {i}-b\right)=\max _ {1 \leq i \leq n} n\left(X _ {i}-b\right) .
$$

(c) Show that the CDF of $Z _ {n}$ is

$$
    G _ {n}(x)=ℙ\left[Z _ {n} \leq x\right]=\left(F\left(b+\frac{x}{n}\right)\right)^{n} .
$$

(d) Derive the limit of $G _ {n}(x)$ as $n \rightarrow \infty$ for $x\lt0$.

(e) Derive the limit of $G _ {n}(x)$ as $n \rightarrow \infty$ for $x \geq 0$.

(f) Find the asymptotic distribution of $Z _ {n}$ as $n \rightarrow \infty$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Use $\lim _ {n \rightarrow \infty}\left(1+\frac{x}{n}\right)^{n}=\exp (x)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $b \gt 0$ so $\mathop{\mathrm{Uniform}}\nolimits[0, b]$ is well-defined and non-degenerate, and assume $X _ 1, \dots, X _ n$ ($n \ge 1$) are i.i.d. $\mathop{\mathrm{Uniform}}\nolimits[0, b]$ random variables with $M _ n = \max _ {1 \le i \le n} X _ i$.

**Note.** Section 8.16 assumes a sample of independent random variables with n observations. The printed hint belongs to part (d). Section 8.16 Exercises. Source passage: Ch_08/Ch_08.md, lines 572-586, 590-592; manuscript p. 177-178.

---

### Exercise 8.11

**Depends on:** Definition 8.1, Exercise 8.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.11** Let $X \sim \mathop{\mathrm{exponential}}\nolimits(1)$ and $M _ {n}=\max _ {i \leq n} X _ {i}$. Derive the asymptotic distribution of $Z _ {n}=$ $M _ {n}-\log n$ using similar steps as in Exercise 8.10.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ 1, \dots, X _ n$ ($n \ge 1$) are i.i.d. $\mathop{\mathrm{exponential}}\nolimits(1)$ random variables with density $f(x) = e^{-x}\mathbb{1}\lbrace x \gt 0\rbrace$ and $M _ n = \max _ {1 \le i \le n} X _ i$.

**Note.** Section 8.16 assumes a sample of independent random variables with n observations. Section 8.16 Exercises. Source passage: Ch_08/Ch_08.md, lines 594-594; manuscript p. 178.
