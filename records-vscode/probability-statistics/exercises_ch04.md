<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch04.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 24 entries (24 Exercise); 24 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 4.1

**Depends on:** Definition 4.3, Definition 4.5, Definition 4.9, Definition 4.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.1** Let $f(x, y)=1 / 4$ for $-1 \leq x \leq 1$ and $-1 \leq y \leq 1$ (and zero elsewhere).

(a) Verify that $f(x, y)$ is a valid density function.

(b) Find the marginal density of $X$.

(c) Find the conditional density of $Y$ given $X=x$.

(d) Find $\mathbb{E}[Y \mid X=x]$.

(e) Determine $\mathbb{P}\left[X^{2}+Y^{2}<1\right]$.

(f) Determine $\mathbb{P}[|X+Y|<2]$.

**Note (addendum).** Mathematical completion (problem hypotheses): In parts (c) and (d), restrict $x$ to $[-1, 1]$ where $f_{X}(x) > 0$ so that $f_{Y \mid X}(y \mid x)$ (`Definition 4.9`) and $\mathbb{E}[Y \mid X = x]$ (`Definition 4.14`) are well-defined.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1580-1592; manuscript p. 109.

---

### Exercise 4.2

**Depends on:** Definition 4.3, Definition 4.5, Definition 4.6, Definition 4.9, Definition 4.13, Definition 4.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.2** Let $f(x, y)=x+y$ for $0 \leq x \leq 1$ and $0 \leq y \leq 1$ (and zero elsewhere).

(a) Verify that $f(x, y)$ is a valid density function.

(b) Find the marginal density of $X$.

(c) Find $\mathbb{E}[Y]$, var $[X], \mathbb{E}[X Y]$ and corr $(X, Y)$.

(d) Find the conditional density of $Y$ given $X=x$.

(e) Find $\mathbb{E}[Y \mid X=x]$.

**Note (addendum).** Mathematical completion (problem hypotheses): In parts (d) and (e), restrict $x$ to $[0, 1]$ where $f_{X}(x) > 0$ so that $f_{Y \mid X}(y \mid x)$ (`Definition 4.9`) and $\mathbb{E}[Y \mid X = x]$ (`Definition 4.14`) are well-defined.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1594-1604; manuscript p. 109.

---

### Exercise 4.3

**Depends on:** Definition 4.3, Definition 4.5, Definition 4.6, Definition 4.9, Definition 4.13, Definition 4.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.3** Let

$$
f(x, y)=\frac{2}{(1+x+y)^{3}}
$$

for $0 \leq x$ and $0 \leq y$.

(a) Verify that $f(x, y)$ is a valid density function.

(b) Find the marginal density of $X$.

(c) Find $\mathbb{E}[Y]$, var $[Y], \mathbb{E}[X Y]$ and corr $(X, Y)$.

(d) Find the conditional density of $Y$ given $X=x$.

(e) Find $\mathbb{E}[Y \mid X=x]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Take $f(x, y) = 0$ whenever $x < 0$ or $y < 0$, and restrict parts (d) and (e) to $x \ge 0$ where $f_{X}(x) > 0$. In part (c), evaluate the improper integrals for $\mathbb{E}[Y]$, $\mathbb{E}[Y^{2}]$, and $\mathbb{E}[XY]$ in the extended nonnegative reals $[0, +\infty]$, and check whether the finite-second-moment requirements of `Definition 4.12` and `Definition 4.13` are satisfied before forming real-valued $\operatorname{var}[Y]$ and $\operatorname{corr}(X, Y)$.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1606-1622; manuscript p. 109-110.

---

### Exercise 4.4

**Depends on:** Definition 4.3, Definition 4.5, Theorem 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.4** Let the joint PDF of $X$ and $Y$ be given by $f(x, y)=g(x) h(y)$ for some functions $g(x)$ and $h(y)$. Let $a=\int_{-\infty}^{\infty} g(x) d x$ and $b=\int_{-\infty}^{\infty} h(x) d x$.

(a) What conditions $a$ and $b$ should satisfy in order for $f(x, y)$ to be a bivariate PDF?

(b) Find the marginal PDF of $X$ and $Y$.

(c) Show that $X$ and $Y$ are independent.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $g, h : \mathbb{R} \to \mathbb{R}$ are Borel-measurable and Lebesgue-integrable ($g, h \in L^{1}(\mathbb{R})$) so that $a$ and $b$ are finite real numbers; note also that for $f(x, y) = g(x)h(y)$ to be nonnegative ($\lambda_{2}$-almost everywhere), $g$ and $h$ must additionally be $\lambda_{1}$-almost everywhere of the same sign (either both $\ge 0$ a.e. or both $\le 0$ a.e.), in addition to the scalar condition on $a$ and $b$ in part (a).

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1624-1630; manuscript p. 110.

---

### Exercise 4.5

**Depends on:** Definition 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.5** Let $F(x, y)$ be the distribution function of $(X, Y)$. Show that

$$
\mathbb{P}[a<X \leq b, c<Y \leq d]=F(b, d)-F(b, c)-F(a, d)+F(a, c) .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $a \le b$ and $c \le d$ in $\mathbb{R}$ so that $(a, b] \times (c, d]$ is a valid rectangle.

**Note.** Asks for a proof of Result (4.3 rectangle probability from the joint distribution). Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1632-1636; manuscript p. 110.

---

### Exercise 4.6

**Depends on:** Definition 4.3, Definition 4.5, Definition 4.11

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.6** Let the joint PDf of $X$ and $Y$ be given by

$$
f(x, y)= \begin{cases}c x y & \text { if } x, y \in[0,1], x+y \leq 1 \\ 0 & \text { otherwise } .\end{cases}
$$

(a) Find the value of $c$ such that $f(x, y)$ is a joint PDF.

(b) Find the marginal distributions of $X$ and $Y$.

(c) Are $X$ and $Y$ independent? Compare your answer to Problem 2 and discuss.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (b), 'marginal distributions' may be read either as the marginal distribution functions $F_{X}, F_{Y}$ (`Definition 4.4`) or, parallel to `Exercise 4.1`–`Exercise 4.4` and `Exercise 4.7`, as the marginal densities $f_{X}, f_{Y}$ (`Definition 4.5`).

**Note.** Part (c) asks for comparison with “Problem 2,” whereas Section 4.27 labels its problems Exercise 4.1–4.24 (Exercise 4.2 does not ask about independence; Exercise 4.4(c) treats product-form densities on ℝ²). Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1638-1648; manuscript p. 110.

---

### Exercise 4.7

**Depends on:** Definition 4.5, Theorem 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.7** Let $X$ and $Y$ have density $f(x, y)=\exp (-x-y)$ for $x>0$ and $y>0$. Find the marginal density of $X$ and $Y$. Are $X$ and $Y$ independent or dependent?

**Note (addendum).** Mathematical completion (problem hypotheses): Take $f(x, y) = 0$ whenever $x \le 0$ or $y \le 0$ so that $f$ is defined on all of $\mathbb{R}^{2}$.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1650-1650; manuscript p. 110.

---

### Exercise 4.8

**Depends on:** Definition 4.3, Theorem 4.24

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.8** Let $X$ and $Y$ have density $f(x, y)=1$ on $0<x<1$ and $0<y<1$. Find the density function of $Z=X Y$.

**Note (addendum).** Mathematical completion (problem hypotheses): Take $f(x, y) = 0$ outside $(0, 1)^{2}$ so that $f$ is defined on all of $\mathbb{R}^{2}$.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1652-1652; manuscript p. 110.

---

### Exercise 4.9

**Depends on:** Theorem 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.9** Let $X$ and $Y$ have density $f(x, y)=12 x y(1-y)$ for $0<x<1$ and $0<y<1$. Are $X$ and $Y$ independent or dependent?

**Note (addendum).** Mathematical completion (problem hypotheses): Take $f(x, y) = 0$ outside $(0, 1)^{2}$ so that $f$ is defined on all of $\mathbb{R}^{2}$.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1654-1654; manuscript p. 110.

---

### Exercise 4.10

**Depends on:** Definition 4.12

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.10** Show that any random variable is uncorrelated with a constant.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X$ has finite variance ($\mathbb{E}[X^{2}] < \infty$ as in `Definition 4.12`, or at minimum $\mathbb{E}|X| < \infty$ so $\mathbb{E}[X]$ is finite), and interpret 'uncorrelated' as $\operatorname{cov}(X, c) = 0$ (`Definition (4.12 uncorrelated random variables)`), since $\operatorname{var}[c] = 0$ leaves $\operatorname{corr}(X, c)$ undefined ($0/0$) under `Definition 4.13`.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1656-1656; manuscript p. 110.

---

### Exercise 4.11

**Depends on:** Definition 4.13, Theorem 4.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.11** Let $X$ and $Y$ be independent random variables with means $\mu_{X}, \mu_{Y}$, and variances $\sigma_{X}^{2}, \sigma_{Y}^{2}$. Find an expression for the correlation of $X Y$ and $Y$ in terms of these means and variances.

**Hint (unverified, from source exercise, not a proof):**
Hint: " $X Y$ " is not a typo.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $0 \le \sigma_{X}^{2} < \infty$, $0 < \sigma_{Y}^{2} < \infty$, and $(\mu_{X}, \sigma_{X}^{2}) \ne (0, 0)$ (so $X$ is not $0$ almost surely), ensuring both $\operatorname{var}[Y] > 0$ and $\operatorname{var}[XY] > 0$ so that $\operatorname{corr}(XY, Y)$ in `Definition 4.13` is well-defined without division by zero.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1658-1658; manuscript p. 110.

---

### Exercise 4.12

**Depends on:** Definition 4.12, Theorem 4.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.12** Prove the following: If $\left(X_{1}, X_{2}, \ldots, X_{m}\right)$ are pairwise uncorrelated

$$
\operatorname{var}\left[\sum_{i=1}^{m} X_{i}\right]=\sum_{i=1}^{m} \operatorname{var}\left[X_{i}\right] .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $m \ge 1$ and $\operatorname{var}[X_{i}] < \infty$ for every $i \in \{1, \ldots, m\}$ so that all pairwise covariances and the variance of $\sum_{i=1}^{m} X_{i}$ are finite and well-defined.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1661-1665; manuscript p. 110.

---

### Exercise 4.13

**Depends on:** Definition 4.5, Definition 4.9, Theorem 4.24, Theorem 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.13** Suppose that $X$ and $Y$ are jointly normal, i.e. they have the joint PDF:

$$
f(x, y)=\frac{1}{2 \pi \sigma_{X} \sigma_{Y} \sqrt{1-\rho^{2}}} \exp \left(-\frac{1}{2\left(1-\rho^{2}\right)}\left(\frac{x^{2}}{\sigma_{X}^{2}}-2 \frac{\rho x y}{\sigma_{X} \sigma_{Y}}+\frac{y^{2}}{\sigma_{Y}^{2}}\right)\right) .
$$

(a) Derive the marginal distribution of $X$ and $Y$ and observe that both are normal distributions.

(b) Derive the conditional distribution of $Y$ given $X=x$. Observe that it is also a normal distribution.

(c) Derive the joint distribution of $(X, Z)$ where $Z=\left(Y / \sigma_{Y}\right)-\left(\rho X / \sigma_{X}\right)$, and then show that $X$ and $Z$ are independent.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\sigma_{X} > 0$, $\sigma_{Y} > 0$, and $\rho \in (-1, 1)$ ($1 - \rho^{2} > 0$) with $(x, y) \in \mathbb{R}^{2}$, so that the joint PDF $f(x, y)$ and transformation $Z$ are real, finite, and free of division by zero.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1667-1677; manuscript p. 111.

---

### Exercise 4.14

**Depends on:** Theorem 4.25

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.14** Let $X_{1} \sim \operatorname{gamma}(r, 1)$ and $X_{2} \sim \operatorname{gamma}(s, 1)$ be independent. Find the distribution of $Y=$ $X_{1}+X_{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume shape parameters $r > 0$ and $s > 0$ (`Definition (3.17 gamma distribution)`) so both gamma distributions are well-defined.

**Note.** Section 3.17 gives the gamma density. Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1679-1679; manuscript p. 111.

---

### Exercise 4.15

**Depends on:** Theorem 4.13, Theorem 4.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.15** Suppose that the distribution of $Y$ conditional on $X=x$ is $\mathrm{N}\left(x, x^{2}\right)$ and the marginal distribution of $X$ is $U[0,1]$.

(a) Find $\mathbb{E}[Y]$.

(b) Find var $[Y]$.

**Note (addendum).** Mathematical completion (problem hypotheses): At the boundary value $x = 0$, interpret $\mathrm{N}(0, 0)$ as the degenerate point mass at $0$ ($\mathbb{P}[Y = 0 \mid X = 0] = 1$; since $X \sim U[0, 1]$ satisfies $\mathbb{P}[X = 0] = 0$, this single boundary point has probability zero).

**Note.** Sections 3.8 and 3.12 give the uniform and normal laws. Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1681-1685; manuscript p. 111.

---

### Exercise 4.16

**Depends on:** Definition 4.12, Definition 4.14, Theorem 4.13

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.16** Prove that for any random variables $X$ and $Y$ with finite variances:

(a) $\operatorname{cov}(X, Y)=\operatorname{cov}(X, \mathbb{E}[Y \mid X])$.

(b) $X$ and $Y-\mathbb{E}[Y \mid X]$ are uncorrelated.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (b), interpret 'uncorrelated' as $\operatorname{cov}(X, Y - \mathbb{E}[Y \mid X]) = 0$ (`Definition (4.12 uncorrelated random variables)`), which remains well-defined even when $\operatorname{var}[X] = 0$ or $\operatorname{var}[Y - \mathbb{E}[Y \mid X]] = 0$ (e.g., when $Y$ is a deterministic function of $X$, where $\operatorname{corr}$ would be $0/0$).

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1687-1691; manuscript p. 111.

---

### Exercise 4.17

**Depends on:** Theorem 4.13, Theorem 4.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.17** Suppose that $Y$ conditional on $X$ is $\mathrm{N}(X, X), \mathbb{E}[X]=\mu$ and $\operatorname{var}[X]=\sigma^{2}$. Find $\mathbb{E}[Y]$ and $\operatorname{var}[Y]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Because $X$ serves as the conditional variance in $\mathrm{N}(X, X)$, assume $\mathbb{P}[X \ge 0] = 1$ (interpreting $\mathrm{N}(0, 0)$ at $X = 0$ as the point mass at $0$), with $\mu \ge 0$ and $0 \le \sigma^{2} < \infty$.

**Note.** Section 3.12 gives the normal parameterization. Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1693-1693; manuscript p. 111.

---

### Exercise 4.18

**Depends on:** Definition (4.24 hierarchical distribution), Theorem 4.13, Theorem 4.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.18** Consider the hierarchical distribution

$$
\begin{aligned}
& X \mid Y \sim \mathrm{~N}\left(Y, \sigma^{2}\right) \\
& Y \sim \operatorname{gamma}(\alpha, \beta) .
\end{aligned}
$$

Find

(a) $\mathbb{E}[X]$. Hint: Use the law of iterated expectations (Theorem 4.13).

(b) $\operatorname{var}[X]$. Hint: Use Theorem 4.14.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\sigma > 0$ (or $\sigma^{2} \ge 0$ with $\mathrm{N}(y, 0) = \delta_{y}$) and gamma parameters $\alpha > 0$ and $\beta > 0$ (`Definition (3.17 gamma distribution)`).

**Note.** Sections 3.12 and 3.17 give the normal and gamma parameterizations. Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1695-1708; manuscript p. 111.

---

### Exercise 4.19

**Depends on:** Definition (4.24 hierarchical distribution), Theorem 4.13, Theorem 4.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.19** Consider the hierarchical distribution

$$
\begin{aligned}
& X \mid N \sim \chi_{2 N}^{2} \\
& N \sim \operatorname{Poisson}(\lambda) .
\end{aligned}
$$

Find

(a) $\mathbb{E}[X]$.

(b) $\operatorname{var}[X]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\lambda > 0$, and on the positive-probability event $\{N = 0\}$ ($\mathbb{P}[N = 0] = e^{-\lambda} > 0$, where the positive-degrees-of-freedom chi-square density in `Definition (3.16 chi-square distribution)` is not defined), interpret $\chi_{0}^{2}$ via the empty sum of squared standard normals as the degenerate point mass at $0$ ($\mathbb{P}[X = 0 \mid N = 0] = 1$).

**Note.** Sections 3.6 and 3.16 give the Poisson and chi-square laws. Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1710-1723; manuscript p. 111.

---

### Exercise 4.20

**Depends on:** Definition 4.12, Definition 4.13

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.20** Find the covariance and correlation between $a+b X$ and $c+d Y$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $a, b, c, d \in \mathbb{R}$ are deterministic constants and $\operatorname{var}[X] < \infty, \operatorname{var}[Y] < \infty$ for the covariance calculation; for the correlation calculation, assume additionally $\operatorname{var}[X] > 0$, $\operatorname{var}[Y] > 0$, $b \ne 0$, and $d \ne 0$ so that $\operatorname{var}[a + bX] > 0$ and $\operatorname{var}[c + dY] > 0$ (`Definition 4.13`).

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1725-1725; manuscript p. 112.

---

### Exercise 4.21

**Depends on:** Definition 4.11, Theorem 4.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.21** If two random variables are independent are they necessarily uncorrelated? Find an example of random variables which are independent yet not uncorrelated.

**Hint (unverified, from source exercise, not a proof):**
Hint: Take a careful look at Theorem 4.8.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1727-1727; manuscript p. 112.

---

### Exercise 4.22

**Depends on:** Definition 4.13

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.22** Let $X$ be a random variable with finite variance. Find the correlation between

(a) $X$ and $X$.

(b) $X$ and $-X$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $0 < \operatorname{var}[X] < \infty$ (non-degenerate $X$), since $\operatorname{var}[X] = 0$ leaves $\operatorname{corr}(X, X)$ and $\operatorname{corr}(X, -X)$ undefined ($0/0$) under `Definition 4.13`.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1731-1735; manuscript p. 112.

---

### Exercise 4.23

**Depends on:** Theorem 4.15

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.23** Use Hölder's inequality (Theorem 4.15 to show the following.

(a) $\mathbb{E}\left|X^{3} Y\right| \leq \mathbb{E}\left(|X|^{4}\right)^{3 / 4} \mathbb{E}\left(|Y|^{4}\right)^{1 / 4}$.

(b) $\mathbb{E}\left|X^{a} Y^{b}\right| \leq \mathbb{E}\left(|X|^{a+b}\right)^{a /(a+b)} \mathbb{E}\left(|Y|^{a+b}\right)^{b /(a+b)}$.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (b), assume $a > 0$ and $b > 0$ so that $(a + b)/a > 1$ and $(a + b)/b > 1$ form valid finite conjugate exponents in `Theorem 4.15`, and read $|X^{a}Y^{b}|$ as $|X|^{a}|Y|^{b}$ so non-integer powers are well-defined when $X$ or $Y$ takes negative values.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1737-1741; manuscript p. 112.

---

### Exercise 4.24

**Depends on:** Theorem 4.16

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.24** Extend Minkowski's inequality (Theorem 4.16) to to show that if $p \geq 1$

$$
\left(\mathbb{E}\left|\sum_{i=1}^{\infty} X_{i}\right|^{p}\right)^{1 / p} \leq \sum_{i=1}^{\infty}\left(\mathbb{E}\left|X_{i}\right|^{p}\right)^{1 / p} .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Unlike finite sums, an arbitrary infinite series $\sum_{i=1}^{\infty} X_{i}$ need not converge (e.g., $X_{i} \equiv (-1)^{i}$ leaves $\left|\sum_{i=1}^{\infty} X_{i}\right|$ undefined); assume either that $\sum_{i=1}^{\infty} X_{i}$ converges $\mathbb{P}$-almost surely, or that $\sum_{i=1}^{\infty} (\mathbb{E}|X_{i}|^{p})^{1/p} < \infty$ (under which $\sum_{i=1}^{\infty} |X_{i}| < \infty$ $\mathbb{P}$-almost surely, defining $\sum_{i=1}^{\infty} X_{i} := 0$ on the $\mathbb{P}$-null divergence set).

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1743-1747; manuscript p. 112.
