<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch02.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 22 entries (22 Exercise); 22 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 2.1

**Depends on:** Theorem 2.4, Example (2.10 uniform density)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.1** Let $X \sim U[0,1]$. Find the PDF of $Y=X^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Because $g(x) = x^{2}$ has vanishing derivative at $x = 0$, restrict $X \sim U[0, 1]$ to the open $\text{probability-}{1}$ interval $(0, 1)$ so $g : (0, 1) \to (0, 1)$ satisfies Theorem 2.4 on $y \in (0, 1)$ (setting $f _ {Y}(y) = 0$ outside $(0, 1){}$).

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1409-1409; manuscript p. 52.

---

### Exercise 2.2

**Depends on:** Definition 2.7, Example (2.8 uniform distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.2** Let $X \sim U[0,1]$. Find the distribution function of $Y=\log \left(\frac{X}{1-X}\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): At the endpoints $X = 0$ and $X = 1$, $\log(X/(1 - X))$ is undefined in $ℝ$; because $ℙ[X \in \lbrace0, 1\rbrace] = 0$ under $X \sim U[0, 1]$, restricting to the open $\text{probability-}{1}$ event $\lbrace0 \lt X \lt 1\rbrace$ makes $Y$ a $ℙ$-almost surely well-defined real-valued random variable.

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1411-1411; manuscript p. 52.

---

### Exercise 2.3

**Depends on:** Theorem 2.2, Definition 2.9, Definition 2.11, Theorem 2.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.3** Define

$$
    F(x)= \begin{cases}0 & \text { if } x\lt0 \cr 1-\exp (-x) & \text { if } x \geq 0 .\end{cases}
$$

(a) Show that $F(x)$ is a CDF.

(b) Find the PDF $f(x)$.

(c) Find $𝔼[X]$.

(d) Find the PDF of $Y=X^{1 / 2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (b), $F$ is not two-sided differentiable at the corner $x = 0$, so determine $f$ up to the Lebesgue-null singleton ${\lbrace0\rbrace}$ via Definition 2.9; in part (d), restrict $g(x) = x^{1/2}$ to the open $\text{probability-}{1}$ half-line $x \gt 0$ when applying Theorem 2.4 (with $f _ {Y}(y) = 0$ for $y \le 0$).

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1413-1421; manuscript p. 52.

---

### Exercise 2.4

**Depends on:** Definition 2.5, Definition 2.15

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.4** A Bernoulli random variable takes the value 1 with probability $p$ and 0 with probability ${1}-p$

$$
    X=\left\lbrace\begin{array}{llc}
    1 & \text { with probability } & p \cr
    0 & \text { with probability } & 1-p .
    \end{array}\right.
$$

Find the mean and variance of $X$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $p \in [0, 1]$ so that $p$ and ${1} - p$ are valid nonnegative probabilities summing to ${1}$.

**Note.** Asks for the Bernoulli mean and variance reported in Section 2.16. Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1423-1432; manuscript p. 53.

---

### Exercise 2.5

**Depends on:** Definition 2.11, Definition 2.15

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.5** Find the mean and variance of $X$ with density $f(x)=\frac{1}{\lambda} \exp \left(-\frac{x}{\lambda}\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume scale parameter ${\lambda \gt 0}$ and support $x \ge 0$ (with $f(x) = 0$ for $x \lt 0$), both omitted in the printed line, so that $f$ integrates to ${1}$ on $ℝ$.

**Note.** Asks for the exponential mean and variance reported in Section 2.16. Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1434-1434; manuscript p. 53.

---

### Exercise 2.6

**Depends on:** Definition 2.5, Definition 2.11, Definition 2.15

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.6** Compute $𝔼[X]$ and $\mathop{\mathrm{var}}\nolimits[X]$ for the following distributions.

(a) $f(x)=a x^{-a-1}, 0\lt x\lt1, a\gt0$.

(b) $f(x)=\frac{1}{n}, x=1,2, \ldots, n$.

(c) $f(x)=\frac{3}{2}(x-1)^{2}, 0\lt x\lt2$.

**Note (addendum).** Part (a) prints f(x) = a x^(−a−1) on 0 < x < 1 with a > 0. This function is not a density: its integral over (0, 1) diverges at zero, so there is no mean or variance to compute. With the exponent a − 1, that is f(x) = a x^(a−1), the function integrates to one on (0, 1).

**Note (addendum).** Mathematical completion (problem hypotheses): Complementing the existing addendum on part (a), assume in parts (a) and (c) that $f(x) = 0$ outside the stated open intervals $(0, 1)$ and $(0, 2)$, respectively, and in part (b) assume $n \in ℕ$ with $n \ge 1$ and read $f(x) = 1/n$ on $\lbrace1, 2, \ldots, n\rbrace$ (zero elsewhere) as a discrete probability mass function $\pi(x) = ℙ[X = x]$ rather than a continuous density.

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1436-1442; manuscript p. 53.

---

### Exercise 2.7

**Depends on:** Theorem 2.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.7** Let $X$ have density

$$
    f _ {X}(x)=\frac{1}{2^{r / 2} \Gamma\left(\frac{r}{2}\right)} x^{r / 2-1} \exp \left(-\frac{x}{2}\right)
$$

for $x \geq 0$. This is known as the **chi-square** distribution. Let $Y=1 / X$. Show that the density of $Y$ is

$$
    f _ {Y}(y)=\frac{1}{2^{r / 2} \Gamma\left(\frac{r}{2}\right)} y^{-r / 2-1} \exp \left(-\frac{1}{2 y}\right)
$$

for $y \geq 0$. This is known as the **inverse chi-square** distribution.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume degrees-of-freedom parameter $r \gt 0$ (omitted in the problem statement, required so $\Gamma(r/2) \in (0, \infty)$ by Definition A.20 and $f _ {X}$ integrates to ${1}$), and read both densities on the strictly positive open half-lines $x \gt 0$ and $y \gt 0$ (with $f _ {X}(x) = 0$ for $x \le 0$ and $f _ {Y}(y) = 0$ for $y \le 0$), since $x^{r/2 - 1}$ (when $0 \lt r \lt 2$), $Y = 1/X$, and $y^{-r/2 - 1}\exp(-1/(2y))$ are undefined at ${0}$ (which has probability ${0}$ under $f _ {X}$).

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1444-1456; manuscript p. 53.

---

### Exercise 2.8

**Depends on:** Definition 2.7, Definition 2.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.8** Show that if the density satisfies $f(x)=f(-x)$ for all $x \in ℝ$ then the distribution function satisfies $F(-x)=1-F(x)$.

**Note.** Asks for the density-to-CDF symmetry implication discussed in Section 2.20. Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1458-1458; manuscript p. 53.

---

### Exercise 2.9

**Depends on:** Theorem 2.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.9** Suppose $X$ has density $f(x)=e^{-x}$ on $x\gt0$. Set $Y=\lambda X$ for ${\lambda\gt0}$. Find the density of $Y$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $f(x) = 0$ for $x \le 0$ (and likewise set $f _ {Y}(y) = 0$ outside the transformed support).

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1460-1460; manuscript p. 53.

---

### Exercise 2.10

**Depends on:** Theorem 2.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.10** Suppose $X$ has density $f(x)=\lambda^{-1} e^{-x / \lambda}$ on $x\gt0$ for some ${\lambda\gt0}$. Set $Y=X^{1 / \alpha}$ for ${\alpha\gt0}$. Find the density of $Y$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $f(x) = 0$ for $x \le 0$ (and set $f _ {Y}(y) = 0$ for $y \le 0$).

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1462-1462; manuscript p. 53.

---

### Exercise 2.11

**Depends on:** Theorem 2.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.11** Suppose $X$ has density $f(x)=e^{-x}$ on $x\gt0$. Set $Y=-\log X$. Find the density of $Y$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $f(x) = 0$ for $x \le 0$, so $ℙ[X \gt 0] = 1$ and $Y = -\log X$ is $ℙ$-almost surely real-valued.

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1464-1464; manuscript p. 53.

---

### Exercise 2.12

**Depends on:** Definition 2.7, Definition 2.9, Definition (2.9 quantiles and percentiles)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.12** Find the median of the density $f(x)=\frac{1}{2} \exp (-\vert x\vert), x \in ℝ$.

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1466-1466; manuscript p. 53.

---

### Exercise 2.13

**Depends on:** Definition 2.15

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.13** Find $a$ which minimizes $𝔼\left[(X-a)^{2}\right]$. Your answer should be a moment of $X$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼[X^{2}] \lt \infty$ so that $a \mapsto 𝔼[(X - a)^{2}]$ is finite on $ℝ$ and admits a unique minimizer (if $𝔼[X^{2}] = \infty$, then $𝔼[(X - a)^{2}] = +\infty$ for every $a \in ℝ$; compare companion `hansen_2022_econometrics :: Result (2.11 best constant predictor)`).

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1468-1468; manuscript p. 53.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Exercise 2.14

**Depends on:** Definition 2.12, Definition (2.9 quantiles and percentiles)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.14** Show that if $X$ is a continuous random variable, then

$$
    \min _ {a} 𝔼\vert X-a\vert=𝔼\vert X-m\vert,
$$

where $m$ is the median of $X$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Work out the integral expression of $𝔼\vert X-a\vert$ and notice that it is differentiable.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼\vert X\vert \lt \infty$ so that $𝔼\vert X - a\vert \lt \infty$ is finite for all $a \in ℝ$ (without $𝔼\vert X\vert \lt \infty$, $𝔼\vert X - a\vert = +\infty$ for every $a \in ℝ$). Also note that under Definition 2.8 ($F$ continuous), any $m \in ℝ$ satisfying $F(m) = 1/2$ is a median (unique if $F$ is strictly increasing across level ${1}/2$), and the hint's integral-differentiation route implicitly assumes $X$ has a continuous density $f$ on $ℝ$ (compare companion `hansen_2022_econometrics :: Theorem 24.1`).

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1470-1476; manuscript p. 53.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Exercise 2.15

**Depends on:** Definition 2.19, Definition 2.17, Definition (2.20 symmetric distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.15** The **skewness** of a distribution is

$$
    \text { skew }=\frac{\mu _ {3}}{\sigma^{3}}
$$

where $\mu _ {3}$ is the $3^{r d}$ central moment.

(a) Show that if the density function is symmetric about some point $a$, then skew $=0$.

(b) Calculate skew for $f(x)=\exp (-x), x \geq 0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Defining $\mathrm{skew} = \mu _ {3}/\sigma^{3}$ (and proving part (a)) requires $𝔼\vert X\vert^{3} \lt \infty$ so that $\mu _ {1}$, $\sigma^{2}$, and $\mu _ {3}$ exist and are finite (symmetric heavy-tailed densities such as Cauchy have undefined $\mu _ {3}$ and $\sigma = \infty$), together with non-degeneracy ${\sigma \gt 0}$ so $\sigma^{3} \ne 0$ (automatic when $X$ has a density). In part (a), 'symmetric about some point $a \in ℝ$' means $f(a + u) = f(a - u)$ for all $u \in ℝ$ (equivalently $X - a$ is symmetric about ${0}$ in `Definition (2.20 symmetric distribution)`), and in part (b) take $f(x) = 0$ for $x \lt 0$.

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1480-1490; manuscript p. 54.

---

### Exercise 2.16

**Depends on:** Definition 2.16, Theorem 2.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.16** Let $X$ be a random variable with $𝔼[X]=1$. Show that $𝔼\left[X^{2}\right]\gt1$ if $X$ is not degenerate.

**Hint (unverified, from source exercise, not a proof):**
Hint: Use Jensen's inequality.

**Note (addendum).** Mathematical completion (problem hypotheses): Implicitly $𝔼\vert X\vert \lt \infty$ (from $𝔼[X] = 1$); either assume $𝔼[X^{2}] \lt \infty$ (as required if using finite real-valued expectations in Mathlib, where non-integrable functions evaluate to ${0}$) or interpret $𝔼[X^{2}] \in [0, \infty]$ via Definition 2.23 (where $+\infty \gt 1$ holds automatically).

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1492-1492; manuscript p. 54.

---

### Exercise 2.17

**Depends on:** Definition 2.15, Definition 2.19

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.17** Let $X$ be a random variable with mean $\mu$ and variance $\sigma^{2}$. Show that $𝔼\left[(X-\mu)^{4}\right] \geq \sigma^{4}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼[X^{2}] \lt \infty$ so $\mu \in ℝ$ and $\sigma^{2} \in [0, \infty)$ are finite, and either assume $𝔼[X^{4}] \lt \infty$ (for finite real-valued expectations) or interpret $𝔼[(X - \mu)^{4}] \in [0, \infty]$ via Definition 2.23.

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1496-1496; manuscript p. 54.

---

### Exercise 2.18

**Depends on:** Definition 2.7, Definition 2.9, Definition (3.23 Weibull distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.18** Suppose the random variable $X$ is a duration (a period of time). Examples include: a spell of unemployment, length of time on a job, length of a labor strike, length of a recession, length of an economic expansion. The **hazard function** $h(x)$ associated with $X$ is

$$
    h(x)=\lim _ {\delta \rightarrow 0} \frac{ℙ[x \leq X \leq x+\delta \mid X \geq x]}{\delta} .
$$

This can be interpreted as the rate of change of the probability of continued survival. If $h(x)$ increases (decreases) with $x$ this is described as **increasing (decreasing) hazard**.

(a) Show that if $X$ has distribution $F$ and density $f$ then $h(x)=f(x) /(1-F(x))$.

(b) Suppose $f(x)=\lambda^{-1} \exp (-x / \lambda)$. Find the hazard function $h(x)$. Is this increasing or decreasing hazard or neither?

(c) Find the hazard function for the Weibull distribution from Section 3.23. Is this increasing or decreasing hazard or neither?

**Note (addendum).** Mathematical completion (problem hypotheses): (1) In the definition of $h(x)$, $\lim _ {\delta\to 0}$ must be read as the *right-hand* limit $\lim _ {\delta\downarrow 0}$ (${\delta \gt 0}$), because for ${\delta \lt 0}$ the interval $[x, x + \delta]$ is empty. (2) Part (a) requires $F(x) \lt 1$ (so $ℙ[X \ge x] = 1 - F(x) \gt 0$) and continuity of $f$ at $x$ (or right-differentiability $F' _ {+}(x) = f(x){}$). (3) In part (b), assume ${\lambda \gt 0}$ and evaluate on the support $x \ge 0$ ($f(x) = 0$ for $x \lt 0$). (4) In part (c), evaluate `Definition (3.23 Weibull distribution)` (${\alpha \gt 0}$, ${\lambda \gt 0}$) on $x \gt 0$ (since $x^{\alpha - 1}$ blows up at $x = 0$ when ${0 \lt \alpha \lt 1}$), where whether the hazard increases, decreases, or is constant depends on the regime of the shape parameter $\alpha$.

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1498-1510; manuscript p. 54.

---

### Exercise 2.19

**Depends on:** Definition (2.21 truncated distribution), Result (2.21 means of truncated distributions)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.19** Let $X \sim U[0,1]$ be uniformly distributed on [0,1]. ( $X$ has density $f(x)=1$ on [0,1], zero elsewhere.) Suppose $X$ is truncated to satisfy $X \leq c$ for some $0\lt c\lt1$.

(a) Find the density function of the truncated variable $X$.

(b) Find $𝔼[X \mid X \leq c]$.

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1512-1516; manuscript p. 54.

---

### Exercise 2.20

**Depends on:** Definition (2.22 censored random variable), Result (2.22 distribution and mean under censoring)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.20** Let $X$ have density $f(x)=e^{-x}$ for $x \geq 0$. Suppose $X$ is censored to satisfy $X^{\ast} \geq c\gt0$. Find the mean of the censored distribution.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $f(x) = 0$ for $x \lt 0$, and read 'censored to satisfy $X^{\ast} \ge c \gt 0$' as lower censoring $X^{\ast} = \max(X, c)$ in `Definition (2.22 censored random variable)`.

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1518-1518; manuscript p. 54.

---

### Exercise 2.21

**Depends on:** Definition 2.4, Definition 2.5, Definition 2.7, Definition 2.9, Definition 2.11

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.21** Surveys routinely ask discrete questions when the underlying variable is continuous. For example, *wage* may be continuous but the survey questions are categorical. Take the following example.

| wage | Frequency |
| :--- | :--- |
| ${\char"24} 0 \leq$ wage $\leq {\char"24} 10$ | 0.1 |
| &#8203;\$10 < wage $\leq$ &#8203;\$20 | 0.4 |
| &#8203;\$20 < wage $\leq$ &#8203;\$30 | 0.3 |
| &#8203;\$30 < wage $\leq$ &#8203;\$40 | 0.2 |

Assume that &#8203;\$40 is the maximal wage.

(a) Plot the discrete distribution function putting the probability mass at the right-most point of each interval. Repeat putting the probability mass at the left-most point of each interval. Compare. What can you say about the true distribution function?

(b) Calculate the expected wage using the two discrete distributions from part (a). Compare.

(c) Make the assumption that the distribution is uniform on each interval. Plot this density function, distribution function, and expected wage. Compare with the above results.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $ℙ[0 \le \mathrm{wage} \le 40] = 1$ (matching total frequency ${0.1} + 0.4 + 0.3 + 0.2 = 1.0$), and in part (a) interpret the 'left-most point' of the half-open intervals $(10, 20]$, $(20, 30]$, and $(30, 40]$ as their left closure endpoints ${\char"24}10$, ${\char"24}20$, and ${\char"24}30$ (along with ${\char"24}0$ for $[0, 10]$).

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1520-1535; manuscript p. 54-55.

---

### Exercise 2.22

**Depends on:** Definition 2.7, Definition 2.13

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.22 First-Order Stochastic Dominance**. A distribution $F(x)$ is said to first-order dominate distribution $G(x)$ if $F(x) \leq G(x)$ for all $x$ and $F(x)\lt G(x)$ for at least one $x$. Show the following proposition: $F$ stochastically dominates $G$ if and only if every utility maximizer with increasing utility in $X$ prefers outcome $X \sim F$ over outcome $X \sim G$.

**Note (addendum).** Mathematical completion (problem hypotheses): Here a 'utility maximizer' evaluates outcomes by expected utility $𝔼[u(X)]$, which requires restricting to Borel-measurable utility functions $u : ℝ \to ℝ$ that are integrable under both $F$ and $G$ ($\int _ {-\infty}^{\infty}\vert u(x)\vert\thinspace dF(x) \lt \infty$ and $\int _ {-\infty}^{\infty}\vert u(x)\vert\thinspace dG(x) \lt \infty$, e.g., all bounded increasing functions; otherwise unbounded utilities on heavy-tailed laws give $𝔼[u(X)] = +\infty$ under both $F$ and $G$). In addition, match strictness conventions consistently: under the stated strict dominance ($F(x) \le G(x)$ for all $x \in ℝ$ with $F(x _ {0}) \lt G(x _ {0})$ at some $x _ {0}$), either interpret 'increasing' as *strictly* increasing ($x _ {1} \lt x _ {2} \implies u(x _ {1}) \lt u(x _ {2}){}$) and 'prefers' as strict inequality $𝔼 _ {F}[u(X)] \gt 𝔼 _ {G}[u(X)]$ for all such $u$, or interpret 'increasing' as *non-decreasing* ($x _ {1} \le x _ {2} \implies u(x _ {1}) \le u(x _ {2}){}$) and 'prefers' in the Pareto sense $𝔼 _ {F}[u(X)] \ge 𝔼 _ {G}[u(X)]$ for all such $u$ with strict inequality $𝔼 _ {F}[u(X)] \gt 𝔼 _ {G}[u(X)]$ for at least one such $u$ (since a utility that is constant on $\lbrace x : F(x) \lt G(x)\rbrace$ yields equality).

**Note.** Section 2.27 Exercises. Source passage: Ch_02/Ch_02.md, lines 1537-1537; manuscript p. 55.
