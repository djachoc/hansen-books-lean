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

(d) Find $𝔼[Y \mid X=x]$.

(e) Determine $ℙ\left[X^{2}+Y^{2}\lt1\right]$.

(f) Determine $ℙ[\vert X+Y\vert\lt2]$.

**Note (addendum).** Mathematical completion (problem hypotheses): In parts (c) and (d), restrict $x$ to $[-1, 1]$ where $f _ {X}(x) \gt 0$ so that $f _ {Y \mid X}(y \mid x)$ (`Definition 4.9`) and $𝔼[Y \mid X = x]$ (`Definition 4.14`) are well-defined.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1580-1592; manuscript p. 109.

---

### Exercise 4.2

**Depends on:** Definition 4.3, Definition 4.5, Definition 4.6, Definition 4.9, Definition 4.13, Definition 4.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.2** Let $f(x, y)=x+y$ for $0 \leq x \leq 1$ and $0 \leq y \leq 1$ (and zero elsewhere).

(a) Verify that $f(x, y)$ is a valid density function.

(b) Find the marginal density of $X$.

(c) Find $𝔼[Y]$, var $[X], 𝔼[X Y]$ and corr $(X, Y)$.

(d) Find the conditional density of $Y$ given $X=x$.

(e) Find $𝔼[Y \mid X=x]$.

**Note (addendum).** Mathematical completion (problem hypotheses): In parts (d) and (e), restrict $x$ to $[0, 1]$ where $f _ {X}(x) \gt 0$ so that $f _ {Y \mid X}(y \mid x)$ (`Definition 4.9`) and $𝔼[Y \mid X = x]$ (`Definition 4.14`) are well-defined.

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

(c) Find $𝔼[Y]$, var $[Y], 𝔼[X Y]$ and corr $(X, Y)$.

(d) Find the conditional density of $Y$ given $X=x$.

(e) Find $𝔼[Y \mid X=x]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Take $f(x, y) = 0$ whenever $x \lt 0$ or $y \lt 0$, and restrict parts (d) and (e) to $x \ge 0$ where $f _ {X}(x) \gt 0$. In part (c), evaluate the improper integrals for $𝔼[Y]$, $𝔼[Y^{2}]$, and $𝔼[X Y]$ in the extended nonnegative reals $[0, +\infty]$, and check whether the finite-second-moment requirements of `Definition 4.12` and `Definition 4.13` are satisfied before forming real-valued $\mathop{\mathrm{var}}\nolimits[Y]$ and $\mathop{\mathrm{corr}}\nolimits(X, Y)$.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1606-1622; manuscript p. 109-110.

---

### Exercise 4.4

**Depends on:** Definition 4.3, Definition 4.5, Theorem 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.4** Let the joint PDF of $X$ and $Y$ be given by $f(x, y)=g(x) h(y)$ for some functions $g(x)$ and $h(y)$. Let $a=\int _ {-\infty}^{\infty} g(x) d x$ and $b=\int _ {-\infty}^{\infty} h(x) d x$.

(a) What conditions $a$ and $b$ should satisfy in order for $f(x, y)$ to be a bivariate PDF?

(b) Find the marginal PDF of $X$ and $Y$.

(c) Show that $X$ and $Y$ are independent.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $g, h : ℝ \to ℝ$ are Borel-measurable and Lebesgue-integrable ($g, h \in L^{1}(ℝ){}$) so that $a$ and $b$ are finite real numbers; note also that for $f(x, y) = g(x)h(y)$ to be nonnegative ($\lambda _ {2}$-almost everywhere), $g$ and $h$ must additionally be $\lambda _ {1}$-almost everywhere of the same sign (either both ${\ge 0}$ a.e. or both ${\le 0}$ a.e.), in addition to the scalar condition on $a$ and $b$ in part (a).

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1624-1630; manuscript p. 110.

---

### Exercise 4.5

**Depends on:** Definition 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.5** Let $F(x, y)$ be the distribution function of $(X, Y)$. Show that

$$
    ℙ[a\lt X \leq b, c\lt Y \leq d]=F(b, d)-F(b, c)-F(a, d)+F(a, c) .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $a \le b$ and $c \le d$ in $ℝ$ so that $(a, b] \times (c, d]$ is a valid rectangle.

**Note.** Asks for a proof of Result (4.3 rectangle probability from the joint distribution). Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1632-1636; manuscript p. 110.

---

### Exercise 4.6

**Depends on:** Definition 4.3, Definition 4.5, Definition 4.11

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.6** Let the joint PDf of $X$ and $Y$ be given by

$$
    f(x, y)= \begin{cases}c x y & \text { if } x, y \in[0,1], x+y \leq 1 \cr 0 & \text { otherwise } .\end{cases}
$$

(a) Find the value of $c$ such that $f(x, y)$ is a joint PDF.

(b) Find the marginal distributions of $X$ and $Y$.

(c) Are $X$ and $Y$ independent? Compare your answer to Problem 2 and discuss.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (b), 'marginal distributions' may be read either as the marginal distribution functions $F _ {X}, F _ {Y}$ (`Definition 4.4`) or, parallel to `Exercise 4.1`–`Exercise 4.4` and `Exercise 4.7`, as the marginal densities $f _ {X}, f _ {Y}$ (`Definition 4.5`).

**Note.** Part (c) asks for comparison with “Problem 2,” whereas Section 4.27 labels its problems Exercise 4.1–4.24 (Exercise 4.2 does not ask about independence; Exercise 4.4(c) treats product-form densities on ℝ²). Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1638-1648; manuscript p. 110.

---

### Exercise 4.7

**Depends on:** Definition 4.5, Theorem 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.7** Let $X$ and $Y$ have density $f(x, y)=\exp (-x-y)$ for $x\gt0$ and $y\gt0$. Find the marginal density of $X$ and $Y$. Are $X$ and $Y$ independent or dependent?

**Note (addendum).** Mathematical completion (problem hypotheses): Take $f(x, y) = 0$ whenever $x \le 0$ or $y \le 0$ so that $f$ is defined on all of $ℝ^{2}$.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1650-1650; manuscript p. 110.

---

### Exercise 4.8

**Depends on:** Definition 4.3, Theorem 4.24

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.8** Let $X$ and $Y$ have density $f(x, y)=1$ on $0\lt x\lt1$ and $0\lt y\lt1$. Find the density function of $Z=X Y$.

**Note (addendum).** Mathematical completion (problem hypotheses): Take $f(x, y) = 0$ outside $(0, 1)^{2}$ so that $f$ is defined on all of $ℝ^{2}$.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1652-1652; manuscript p. 110.

---

### Exercise 4.9

**Depends on:** Theorem 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.9** Let $X$ and $Y$ have density $f(x, y)=12 x y(1-y)$ for $0\lt x\lt1$ and $0\lt y\lt1$. Are $X$ and $Y$ independent or dependent?

**Note (addendum).** Mathematical completion (problem hypotheses): Take $f(x, y) = 0$ outside $(0, 1)^{2}$ so that $f$ is defined on all of $ℝ^{2}$.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1654-1654; manuscript p. 110.

---

### Exercise 4.10

**Depends on:** Definition 4.12

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.10** Show that any random variable is uncorrelated with a constant.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X$ has finite variance ($𝔼[X^{2}] \lt \infty$ as in `Definition 4.12`, or at minimum $𝔼\vert X\vert \lt \infty$ so $𝔼[X]$ is finite), and interpret 'uncorrelated' as $\mathop{\mathrm{cov}}\nolimits(X, c) = 0$ (`Definition (4.12 uncorrelated random variables)`), since $\mathop{\mathrm{var}}\nolimits[c] = 0$ leaves $\mathop{\mathrm{corr}}\nolimits(X, c)$ undefined (${0}/0$) under `Definition 4.13`.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1656-1656; manuscript p. 110.

---

### Exercise 4.11

**Depends on:** Definition 4.13, Theorem 4.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.11** Let $X$ and $Y$ be independent random variables with means $\mu _ {X}, \mu _ {Y}$, and variances $\sigma _ {X}^{2}, \sigma _ {Y}^{2}$. Find an expression for the correlation of $X Y$ and $Y$ in terms of these means and variances.

**Hint (unverified, from source exercise, not a proof):**
Hint: " $X Y$ " is not a typo.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $0 \le \sigma _ {X}^{2} \lt \infty$, $0 \lt \sigma _ {Y}^{2} \lt \infty$, and $(\mu _ {X}, \sigma _ {X}^{2}) \ne (0, 0)$ (so $X$ is not ${0}$ almost surely), ensuring both $\mathop{\mathrm{var}}\nolimits[Y] \gt 0$ and $\mathop{\mathrm{var}}\nolimits[XY] \gt 0$ so that $\mathop{\mathrm{corr}}\nolimits(XY, Y)$ in `Definition 4.13` is well-defined without division by zero.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1658-1658; manuscript p. 110.

---

### Exercise 4.12

**Depends on:** Definition 4.12, Theorem 4.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.12** Prove the following: If $\left(X _ {1}, X _ {2}, \ldots, X _ {m}\right)$ are pairwise uncorrelated

$$
    \mathop{\mathrm{var}}\nolimits\left[\sum _ {i=1}^{m} X _ {i}\right]=\sum _ {i=1}^{m} \mathop{\mathrm{var}}\nolimits\left[X _ {i}\right] .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $m \ge 1$ and $\mathop{\mathrm{var}}\nolimits[X _ {i}] \lt \infty$ for every $i \in \lbrace1, \ldots, m\rbrace$ so that all pairwise covariances and the variance of $\sum _ {i=1}^{m} X _ {i}$ are finite and well-defined.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1661-1665; manuscript p. 110.

---

### Exercise 4.13

**Depends on:** Definition 4.5, Definition 4.9, Theorem 4.24, Theorem 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.13** Suppose that $X$ and $Y$ are jointly normal, i.e. they have the joint PDF:

$$
    f(x, y)=\frac{1}{2 \pi \sigma _ {X} \sigma _ {Y} \sqrt{1-\rho^{2}}} \exp \left(-\frac{1}{2\left(1-\rho^{2}\right)}\left(\frac{x^{2}}{\sigma _ {X}^{2}}-2 \frac{\rho x y}{\sigma _ {X} \sigma _ {Y}}+\frac{y^{2}}{\sigma _ {Y}^{2}}\right)\right) .
$$

(a) Derive the marginal distribution of $X$ and $Y$ and observe that both are normal distributions.

(b) Derive the conditional distribution of $Y$ given $X=x$. Observe that it is also a normal distribution.

(c) Derive the joint distribution of $(X, Z)$ where $Z=\left(Y / \sigma _ {Y}\right)-\left(\rho X / \sigma _ {X}\right)$, and then show that $X$ and $Z$ are independent.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\sigma _ {X} \gt 0$, $\sigma _ {Y} \gt 0$, and $\rho \in (-1, 1)$ ($1 - \rho^{2} \gt 0$) with $(x, y) \in ℝ^{2}$, so that the joint PDF $f(x, y)$ and transformation $Z$ are real, finite, and free of division by zero.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1667-1677; manuscript p. 111.

---

### Exercise 4.14

**Depends on:** Theorem 4.25

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.14** Let $X _ {1} \sim \mathop{\mathrm{gamma}}\nolimits(r, 1)$ and $X _ {2} \sim \mathop{\mathrm{gamma}}\nolimits(s, 1)$ be independent. Find the distribution of $Y=$ $X _ {1}+X _ {2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume shape parameters $r \gt 0$ and $s \gt 0$ (`Definition (3.17 gamma distribution)`) so both gamma distributions are well-defined.

**Note.** Section 3.17 gives the gamma density. Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1679-1679; manuscript p. 111.

---

### Exercise 4.15

**Depends on:** Theorem 4.13, Theorem 4.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.15** Suppose that the distribution of $Y$ conditional on $X=x$ is $\mathrm{N}\left(x, x^{2}\right)$ and the marginal distribution of $X$ is $U[0,1]$.

(a) Find $𝔼[Y]$.

(b) Find var $[Y]$.

**Note (addendum).** Mathematical completion (problem hypotheses): At the boundary value $x = 0$, interpret $\mathrm{N}(0, 0)$ as the degenerate point mass at ${0}$ ($ℙ[Y = 0 \mid X = 0] = 1$; since $X \sim U[0, 1]$ satisfies $ℙ[X = 0] = 0$, this single boundary point has probability zero).

**Note.** Sections 3.8 and 3.12 give the uniform and normal laws. Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1681-1685; manuscript p. 111.

---

### Exercise 4.16

**Depends on:** Definition 4.12, Definition 4.14, Theorem 4.13

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.16** Prove that for any random variables $X$ and $Y$ with finite variances:

(a) $\mathop{\mathrm{cov}}\nolimits(X, Y)=\mathop{\mathrm{cov}}\nolimits(X, 𝔼[Y \mid X])$.

(b) $X$ and $Y-𝔼[Y \mid X]$ are uncorrelated.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (b), interpret 'uncorrelated' as $\mathop{\mathrm{cov}}\nolimits(X, Y - 𝔼[Y \mid X]) = 0$ (`Definition (4.12 uncorrelated random variables)`), which remains well-defined even when $\mathop{\mathrm{var}}\nolimits[X] = 0$ or $\mathop{\mathrm{var}}\nolimits[Y - 𝔼[Y \mid X]] = 0$ (e.g., when $Y$ is a deterministic function of $X$, where $\mathop{\mathrm{corr}}\nolimits$ would be ${0}/0$).

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1687-1691; manuscript p. 111.

---

### Exercise 4.17

**Depends on:** Theorem 4.13, Theorem 4.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.17** Suppose that $Y$ conditional on $X$ is $\mathrm{N}(X, X), 𝔼[X]=\mu$ and $\mathop{\mathrm{var}}\nolimits[X]=\sigma^{2}$. Find $𝔼[Y]$ and $\mathop{\mathrm{var}}\nolimits[Y]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Because $X$ serves as the conditional variance in $\mathrm{N}(X, X)$, assume $ℙ[X \ge 0] = 1$ (interpreting $\mathrm{N}(0, 0)$ at $X = 0$ as the point mass at ${0}$), with ${\mu \ge 0}$ and $0 \le \sigma^{2} \lt \infty$.

**Note.** Section 3.12 gives the normal parameterization. Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1693-1693; manuscript p. 111.

---

### Exercise 4.18

**Depends on:** Definition (4.24 hierarchical distribution), Theorem 4.13, Theorem 4.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.18** Consider the hierarchical distribution

$$
    \begin{aligned}
    & X \mid Y \sim \mathrm{\nobreakspace N}\left(Y, \sigma^{2}\right) \cr
    & Y \sim \mathop{\mathrm{gamma}}\nolimits(\alpha, \beta) .
    \end{aligned}
$$

Find

(a) $𝔼[X]$. Hint: Use the law of iterated expectations (Theorem 4.13).

(b) $\mathop{\mathrm{var}}\nolimits[X]$. Hint: Use Theorem 4.14.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume ${\sigma \gt 0}$ (or $\sigma^{2} \ge 0$ with $\mathrm{N}(y, 0) = \delta _ {y}$) and gamma parameters ${\alpha \gt 0}$ and ${\beta \gt 0}$ (`Definition (3.17 gamma distribution)`).

**Note.** Sections 3.12 and 3.17 give the normal and gamma parameterizations. Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1695-1708; manuscript p. 111.

---

### Exercise 4.19

**Depends on:** Definition (4.24 hierarchical distribution), Theorem 4.13, Theorem 4.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.19** Consider the hierarchical distribution

$$
    \begin{aligned}
    & X \mid N \sim \chi _ {2 N}^{2} \cr
    & N \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda) .
    \end{aligned}
$$

Find

(a) $𝔼[X]$.

(b) $\mathop{\mathrm{var}}\nolimits[X]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume ${\lambda \gt 0}$, and on the positive-probability event $\lbrace N = 0\rbrace$ ($ℙ[N = 0] = e^{-\lambda} \gt 0$, where the positive-degrees-of-freedom chi-square density in `Definition (3.16 chi-square distribution)` is not defined), interpret $\chi _ {0}^{2}$ via the empty sum of squared standard normals as the degenerate point mass at ${0}$ ($ℙ[X = 0 \mid N = 0] = 1$).

**Note.** Sections 3.6 and 3.16 give the Poisson and chi-square laws. Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1710-1723; manuscript p. 111.

---

### Exercise 4.20

**Depends on:** Definition 4.12, Definition 4.13

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.20** Find the covariance and correlation between $a+b X$ and $c+d Y$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $a, b, c, d \in ℝ$ are deterministic constants and $\mathop{\mathrm{var}}\nolimits[X] \lt \infty, \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$ for the covariance calculation; for the correlation calculation, assume additionally $\mathop{\mathrm{var}}\nolimits[X] \gt 0$, $\mathop{\mathrm{var}}\nolimits[Y] \gt 0$, $b \ne 0$, and $d \ne 0$ so that $\mathop{\mathrm{var}}\nolimits[a + bX] \gt 0$ and $\mathop{\mathrm{var}}\nolimits[c + dY] \gt 0$ (`Definition 4.13`).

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

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $0 \lt \mathop{\mathrm{var}}\nolimits[X] \lt \infty$ (non-degenerate $X$), since $\mathop{\mathrm{var}}\nolimits[X] = 0$ leaves $\mathop{\mathrm{corr}}\nolimits(X, X)$ and $\mathop{\mathrm{corr}}\nolimits(X, -X)$ undefined (${0}/0$) under `Definition 4.13`.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1731-1735; manuscript p. 112.

---

### Exercise 4.23

**Depends on:** Theorem 4.15

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.23** Use Hölder's inequality (Theorem 4.15 to show the following.

(a) $𝔼\left\vert X^{3} Y\right\vert \leq 𝔼\left(\vert X\vert^{4}\right)^{3 / 4} 𝔼\left(\vert Y\vert^{4}\right)^{1 / 4}$.

(b) $𝔼\left\vert X^{a} Y^{b}\right\vert \leq 𝔼\left(\vert X\vert^{a+b}\right)^{a /(a+b)} 𝔼\left(\vert Y\vert^{a+b}\right)^{b /(a+b)}$.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (b), assume $a \gt 0$ and $b \gt 0$ so that $(a + b)/a \gt 1$ and $(a + b)/b \gt 1$ form valid finite conjugate exponents in `Theorem 4.15`, and read $\vert X^{a}Y^{b}\vert$ as $\vert X\vert^{a}\vert Y\vert^{b}$ so non-integer powers are well-defined when $X$ or $Y$ takes negative values.

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1737-1741; manuscript p. 112.

---

### Exercise 4.24

**Depends on:** Theorem 4.16

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.24** Extend Minkowski's inequality (Theorem 4.16) to to show that if $p \geq 1$

$$
    \left(𝔼\left\vert\sum _ {i=1}^{\infty} X _ {i}\right\vert^{p}\right)^{1 / p} \leq \sum _ {i=1}^{\infty}\left(𝔼\left\vert X _ {i}\right\vert^{p}\right)^{1 / p} .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Unlike finite sums, an arbitrary infinite series $\sum _ {i=1}^{\infty} X _ {i}$ need not converge (e.g., $X _ {i} \equiv (-1)^{i}$ leaves $\left\vert\sum _ {i=1}^{\infty} X _ {i}\right\vert$ undefined); assume either that $\sum _ {i=1}^{\infty} X _ {i}$ converges $ℙ$-almost surely, or that $\sum _ {i=1}^{\infty} (𝔼\vert X _ {i}\vert^{p})^{1/p} \lt \infty$ (under which $\sum _ {i=1}^{\infty} \vert X _ {i}\vert \lt \infty$ $ℙ$-almost surely, defining $\sum _ {i=1}^{\infty} X _ {i} := 0$ on the $ℙ$-null divergence set).

**Note.** Section 4.27 Exercises. Source passage: Ch_04/Ch_04.md, lines 1743-1747; manuscript p. 112.
