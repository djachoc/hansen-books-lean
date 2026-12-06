<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch03.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 14 entries (14 Exercise); 14 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 3.1

**Depends on:** Definition (3.2 Bernoulli distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.1** For the Bernoulli distribution show

(a) $\sum_{x=0}^{1} \pi(x \mid p)=1$.

(b) $\mathbb{E}[X]=p$.

(c) $\operatorname{var}[X]=p(1-p)$.

**Note.** Section 3.27 Exercises. Source passage: Ch_03/Ch_03.md, lines 741-747; manuscript p. 71.

---

### Exercise 3.2

**Depends on:** Definition (3.4 binomial distribution), Theorem 1.11

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.2** For the Binomial distribution show

(a) $\sum_{x=0}^{n} \pi(x \mid n, p)=1$.

Hint: Use the Binomial Theorem.

(b) $\mathbb{E}[X]=n p$.

(c) $\operatorname{var}[X]=n p(1-p)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an integer trial count $n \in \{1, 2, \dots\}$ alongside $0 < p < 1$ from `Definition (3.4 binomial distribution)` (extending to $n = 0$ and $p \in [0, 1]$ under $0^{0} = 1$) so that the upper summation limit $n$ and binomial coefficients $\binom{n}{x}$ are well-defined.

**Note.** Section 3.27 Exercises. Source passage: Ch_03/Ch_03.md, lines 749-757; manuscript p. 71.

---

### Exercise 3.3

**Depends on:** Definition (3.6 Poisson distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.3** For the Poisson distribution show

(a) $\sum_{x=0}^{\infty} \pi(x \mid \lambda)=1$.

(b) $\mathbb{E}[X]=\lambda$.

(c) $\operatorname{var}[X]=\lambda$.

**Note.** Section 3.27 Exercises. Source passage: Ch_03/Ch_03.md, lines 759-765; manuscript p. 71.

---

### Exercise 3.4

**Depends on:** Definition (3.8 uniform distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.4** For the $U[a, b]$ distribution show

(a) $\int_{a}^{b} f(x \mid a, b) d x=1$.

(b) $\mathbb{E}[X]=(b-a) / 2$

(c) $\operatorname{var}[X]=(b-a) / 12$.

**Note (printed slip).** Part (b) asks for $(b-a)/2$. Section 3.8 gives the uniform mean as $(b+a)/2$.

**Note (printed slip).** Part (c) asks for $(b-a)/12$. Section 3.8 gives the uniform variance as $(b-a)^2/12$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $-\infty < a < b < \infty$ (omitted in both `Definition (3.8 uniform distribution)` and the exercise statement) so that $f(x \mid a, b) = \frac{1}{b-a}\mathbb{1}\{a \le x \le b\}$ is finite and nonnegative, and read the misprinted targets in parts (b) and (c) as $(b+a)/2$ and $(b-a)^{2}/12$ as noted above.

**Note.** Section 3.27 Exercises. Source passage: Ch_03/Ch_03.md, lines 767-773; manuscript p. 71.

---

### Exercise 3.5

**Depends on:** Definition (3.9 exponential distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.5** For the exponential distribution show

(a) $\int_{0}^{\infty} f(x \mid \lambda) d x=1$.

(b) $\mathbb{E}[X]=\lambda$.

(c) $\operatorname{var}[X]=\lambda^{2}$.

**Note.** Section 3.27 Exercises. Source passage: Ch_03/Ch_03.md, lines 775-781; manuscript p. 71-72.

---

### Exercise 3.6

**Depends on:** Definition (3.10 double exponential distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.6** For the double exponential distribution show

(a) $\int_{-\infty}^{\infty} f(x \mid \lambda) d x=1$.

(b) $\mathbb{E}[X]=0$.

(c) $\operatorname{var}[X]=2 \lambda^{2}$.

**Note.** Section 3.27 Exercises. Source passage: Ch_03/Ch_03.md, lines 783-789; manuscript p. 72.

---

### Exercise 3.7

**Depends on:** Definition (3.16 chi-square distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.7** For the chi-square density $f(x \mid r)$ show

(a) $\int_{0}^{\infty} f(x \mid r) d x=1$.

(b) $\mathbb{E}[X]=r$.

(c) $\operatorname{var}[X]=2 r$.

**Note.** Section 3.27 Exercises. Source passage: Ch_03/Ch_03.md, lines 791-797; manuscript p. 72.

---

### Exercise 3.8

**Depends on:** Definition (3.16 chi-square distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.8** Show Theorem 3.3.

**Hint (unverified, from source exercise, not a proof):**
Hint: Show that $x^{-1} f(x \mid r)=\frac{1}{r-2} f(x \mid r-2)$.

**Note (addendum).** Theorem 3.3 is printed for $r\ge 2$. At $r=2$ the right-hand side of the hint has denominator $r-2=0$ and a chi-square density with zero degrees of freedom, so the hint and the value $1/(r-2)$ apply only for $r>2$.

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to restricting $r \ge 2$ to $r > 2$ (as noted in the remark above), read the pointwise hint identity $x^{-1}f(x \mid r) = \frac{1}{r-2}f(x \mid r-2)$ on $x > 0$ rather than at the boundary $x = 0$ of `Definition (3.16 chi-square distribution)`, where $x^{-1}$ is undefined.

**Note.** Asks for a proof of Theorem 3.3. Section 3.27 Exercises. Source passage: Ch_03/Ch_03.md, lines 799-799; manuscript p. 72.

---

### Exercise 3.9

**Depends on:** Definition (3.17 gamma distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.9** For the gamma distribution show

(a) $\int_{0}^{\infty} f(x \mid \alpha, \beta) d x=1$.

(b) $\mathbb{E}[X]=\frac{\alpha}{\beta}$.

(c) $\operatorname{var}[X]=\frac{\alpha}{\beta^{2}}$.

**Note.** Section 3.27 Exercises. Source passage: Ch_03/Ch_03.md, lines 802-808; manuscript p. 72.

---

### Exercise 3.10

**Depends on:** Definition (3.17 gamma distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.10** Suppose $X \sim \operatorname{gamma}(\alpha, \beta)$. Set $Y=\lambda X$. Find the density of $Y$. Which distribution is this?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\lambda > 0$ (in addition to $\alpha > 0$ and $\beta > 0$ from `Definition (3.17 gamma distribution)`): if $\lambda = 0$, $Y = 0$ is degenerate with no Lebesgue density, and if $\lambda < 0$, $Y$ is supported on $(-\infty, 0]$ rather than $[0, \infty)$.

**Note.** Section 3.27 Exercises. Source passage: Ch_03/Ch_03.md, lines 810-810; manuscript p. 72.

---

### Exercise 3.11

**Depends on:** Definition (3.21 Pareto distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.11** For the Pareto distribution show

(a) $\int_{\beta}^{\infty} f(x \mid \alpha, \beta) d x=1$.

(b) $F(x \mid \alpha, \beta)=1-\frac{\beta^{\alpha}}{x^{\alpha}}, x \geq \beta$.

(c) $\mathbb{E}[X]=\frac{\alpha \beta}{\alpha-1}$.

(d) $\operatorname{var}[X]=\frac{\alpha \beta^{2}}{(\alpha-1)^{2}(\alpha-2)}$.

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to $\alpha > 0$ and $\beta > 0$ from `Definition (3.21 Pareto distribution)`, part (c) requires $\alpha > 1$ (for $0 < \alpha \le 1$, $\mathbb{E}[X] = +\infty$ and $\frac{\alpha\beta}{\alpha-1}$ is undefined or negative) and part (d) requires $\alpha > 2$ (for $1 < \alpha \le 2$, $\operatorname{var}[X] = +\infty$ and $\frac{\alpha\beta^{2}}{(\alpha-1)^{2}(\alpha-2)}$ is undefined or negative); in part (b), extend $F(x \mid \alpha, \beta) = 0$ for $x < \beta$.

**Note.** Section 3.27 Exercises. Source passage: Ch_03/Ch_03.md, lines 812-820; manuscript p. 72.

---

### Exercise 3.12

**Depends on:** Definition (3.15 logistic distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.12** For the logistic distribution show

(a) $F(x)$ is a valid distribution function.

(b) The density function is $f(x)=\exp (-x) /(1+\exp (-x))^{2}=F(x)(1-F(x))$.

(c) The density $f(x)$ is symmetric about zero.

**Note.** Section 3.27 Exercises. Source passage: Ch_03/Ch_03.md, lines 822-828; manuscript p. 72.

---

### Exercise 3.13

**Depends on:** Definition (3.22 lognormal distribution), Definition (3.12 normal distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.13** For the lognormal distribution show

(a) The density is obtained by the transformation $X=\exp (Y)$ with $Y \sim \mathrm{~N}(\theta, v)$.

(b) $\mathbb{E}[X]=\exp (\theta+v / 2)$.

**Note.** Section 3.27 Exercises. Source passage: Ch_03/Ch_03.md, lines 830-834; manuscript p. 72-73.

---

### Exercise 3.14

**Depends on:** Definition (3.25 mixture of normals), Definition (3.12 standard normal and scaled density notation)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.14** For the mixture of normals distribution show

(a) $\int_{-\infty}^{\infty} f(x) d x=1$.

(b) $F(x)=\sum_{m=1}^{M} p_{m} \Phi\left(\frac{x-\mu_{m}}{\sigma_{m}}\right)$.

(c) $\mathbb{E}[X]=\sum_{m=1}^{M} p_{m} \mu_{m}$.

(d) $\mathbb{E}\left[X^{2}\right]=\sum_{m=1}^{M} p_{m}\left(\sigma_{m}^{2}+\mu_{m}^{2}\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume integer $M \ge 1$, nonnegative weights $p_{m} \ge 0$ for all $m \in \{1, \dots, M\}$ with $\sum_{m=1}^{M} p_{m} = 1$, $\mu_{m} \in \mathbb{R}$, and $\sigma_{m} = +\sqrt{\sigma_{m}^{2}} > 0$ (`Definition (3.25 mixture of normals)` states $\sum_{m=1}^{M} p_{m} = 1$ without $p_{m} \ge 0$ or $\sigma_{m}^{2} > 0$, both of which are needed for $f$ and $F$ to define a probability distribution).

**Note.** Section 3.27 Exercises. Source passage: Ch_03/Ch_03.md, lines 836-844; manuscript p. 73.
