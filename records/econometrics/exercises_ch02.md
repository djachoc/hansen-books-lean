<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch02.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 22 entries (22 Exercise); 22 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 2.1

**Depends on:** Theorem 2.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.1** Find $𝔼\left[𝔼\left[𝔼\left[Y \mid X _ {1}, X _ {2}, X _ {3}\right] \mid X _ {1}, X _ {2}\right] \mid X _ {1}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): For the nested conditional expectations to exist via `Theorem 2.13` and `Theorem 2.2`, assume $𝔼\vert Y\vert \lt \infty$ on $(\Omega, ℱ, ℙ)$, with equality of conditional expectations understood $ℙ$-almost surely.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2044-2044; manuscript p. 58.

---

### Exercise 2.2

**Depends on:** Theorem 2.1, Theorem 2.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.2** If $𝔼[Y \mid X]=a+b X$, find $𝔼[Y X]$ as a function of moments of $X$.

**Note (addendum).** Mathematical completion (problem hypotheses): For $𝔼[Y \mid X]$, $𝔼[Y X]$, and the resulting moments of $X$ to exist and satisfy `Theorem 2.3`, assume $𝔼\vert Y\vert \lt \infty$, $𝔼\vert YX\vert \lt \infty$, and $𝔼[X^{2}] \lt \infty$ (sufficiently $𝔼[Y^{2}] \lt \infty$ and $𝔼[X^{2}] \lt \infty$).

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2046-2046; manuscript p. 58.

---

### Exercise 2.3

**Depends on:** Definition (2.8 CEF error), Theorem 2.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.3** Prove Theorem 2.4.4 using the law of iterated expectations.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼\vert Y\vert \lt \infty$, $h : ℝ^{k} \to ℝ$ is Borel-measurable, and $𝔼\vert h(X)e\vert \lt \infty$ (note that pulling $h(X)$ outside $𝔼[h(X)e \mid X]$ invokes the general product-integrability form of `Theorem 2.3` under $𝔼\vert e\vert \lt \infty$ and $𝔼\vert h(X)e\vert \lt \infty$, without requiring $𝔼\vert h(X)\vert \lt \infty$).

**Note.** Asks for a proof of part 4 of Theorem 2.4, printed as “Theorem 2.4.4”. Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2048-2048; manuscript p. 58.

---

### Exercise 2.4

**Depends on:** Definition (2.5 conditional expectation function), Definition 2.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.4** Suppose that the random variables $Y$ and $X$ only take the values 0 and 1, and have the following joint probability distribution

| &nbsp; | $X=0$ | $X=1$ |
| :--- | :--- | :--- |
| $Y=0$ | .1 | .2 |
| $Y=1$ | .4 | .3 |

Find $𝔼[Y \mid X], 𝔼\left[Y^{2} \mid X\right]$, and $\mathop{\mathrm{var}}\nolimits[Y \mid X]$ for $X=0$ and $X=1$.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2050-2057; manuscript p. 59.

---

### Exercise 2.5

**Depends on:** Definition 2.2, Theorem 2.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.5** Show that $\sigma^{2}(X)$ is the best predictor of $e^{2}$ given $X$ :

(a) Write down the mean-squared error of a predictor $h(X)$ for $e^{2}$.

(b) What does it mean to be predicting $e^{2}$ ?

(c) Show that $\sigma^{2}(X)$ minimizes the mean-squared error and is thus the best predictor.

**Note (addendum).** Mathematical completion (problem hypotheses): Applying squared-error prediction (`Theorem 2.7`) to the target variable $W := e^{2}$ in parts (a) and (c) requires finite fourth moment $𝔼[Y^{4}] \lt \infty$ (equivalently $𝔼\vert Y\vert \lt \infty$ and $𝔼[e^{4}] \lt \infty$ via `Theorem 2.4` part 3 at $r = 4$) so that $𝔼[(e^{2} - \sigma^{2}(X))^{2}] \lt \infty$, with candidate predictors $h : ℝ^{k} \to ℝ$ restricted to Borel-measurable functions.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2059-2065; manuscript p. 59.

---

### Exercise 2.6

**Depends on:** Definition (2.8 CEF error), Definition (2.10 regression variance), Theorem 2.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.6** Use $Y=m(X)+e$ to show that $\mathop{\mathrm{var}}\nolimits[Y]=\mathop{\mathrm{var}}\nolimits[m(X)]+\sigma^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼[Y^{2}] \lt \infty$ so that $m(X) = 𝔼[Y \mid X] \in L^{2}(ℙ)$ (`Result (Conditional Expectation Inequality B.29)`), $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[e] \lt \infty$ (`Theorem 2.5`), and $\mathop{\mathrm{var}}\nolimits[Y] \lt \infty$ are all finite and well-defined.

**Note.** Asks for the unconditional variance decomposition using the CEF and its error. Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2067-2067; manuscript p. 59.

---

### Exercise 2.7

**Depends on:** Definition 2.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.7** Show that the conditional variance can be written as $\sigma^{2}(X)=𝔼\left[Y^{2} \mid X\right]-(𝔼[Y \mid X])^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼[Y^{2}] \lt \infty$ (`Definition 2.1`) so that both $𝔼[Y^{2} \mid X] \in L^{1}(ℙ)$ and $(𝔼[Y \mid X])^{2} \in L^{1}(ℙ)$ are $ℙ$-almost surely finite (avoiding $\infty - \infty$), with the identity understood $ℙ$-almost surely.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2069-2069; manuscript p. 59.

---

### Exercise 2.8

**Depends on:** Definition 2.1, Definition (2.15 linear CEF model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.8** Suppose that $Y$ is discrete-valued, taking values only on the non-negative integers, and the conditional distribution of $Y$ given $X=x$ is Poisson:

$$
    ℙ[Y=j \mid X=x]=\frac{\exp \left(-x^{\prime} \beta\right)\left(x^{\prime} \beta\right)^{j}}{j!}, \quad j=0,1,2, \ldots
$$

Compute $𝔼[Y \mid X]$ and $\mathop{\mathrm{var}}\nolimits[Y \mid X]$. Does this justify a linear regression model of the form $Y=X^{\prime} \beta+e$ ?

**Hint (unverified, from source exercise, not a proof):**
Hint: If $ℙ[Y=j]=\frac{\exp (-\lambda) \lambda^{j}}{j!}$ then $𝔼[Y]=\lambda$ and $\mathop{\mathrm{var}}\nolimits[Y]=\lambda$.

**Note (addendum).** Mathematical completion (problem hypotheses): For the displayed conditional Poisson mass function $ℙ[Y = j \mid X = x] = \exp(-x^{\prime}\beta)(x^{\prime}\beta)^{j}/j!$ ($j = 0, 1, 2, \ldots$) to be nonnegative and sum to ${1}$, the support of $X$ and parameter $\beta \in ℝ^{k}$ must satisfy $X^{\prime}\beta \gt 0$ $ℙ$-almost surely (or $X^{\prime}\beta \ge 0$ $ℙ$-a.s. under the convention $0^{0} := 1$ at $x^{\prime}\beta = 0$; if $x^{\prime}\beta \lt 0$, $\text{odd-}j$ probabilities are strictly negative!), together with $𝔼[X^{\prime}\beta] \lt \infty$ so $𝔼\vert Y\vert \lt \infty$.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2071-2077; manuscript p. 59.

---

### Exercise 2.9

**Depends on:** Definition (2.17 saturated dummy variable regression model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.9** Suppose you have two regressors: $X _ {1}$ is binary (takes values 0 and 1) and $X _ {2}$ is categorical with 3 categories $(A, B, C)$. Write $𝔼\left[Y \mid X _ {1}, X _ {2}\right]$ as a linear regression.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼\vert Y\vert \lt \infty$ so $𝔼[Y \mid X _ {1}, X _ {2}]$ exists (`Theorem 2.13`), and for unique identification of all coefficients in the saturated linear regression representation, assume all six joint cells $(x _ {1}, x _ {2}) \in \lbrace0, 1\rbrace \times \lbrace A, B, C\rbrace$ have strictly positive probability $ℙ[X _ {1} = x _ {1}, X _ {2} = x _ {2}] \gt 0$.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2081-2081; manuscript p. 59.

---

### Exercise 2.10

**Depends on:** Definition (2.15 linear CEF model), Theorem 2.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.10** True or False. If $Y=X \beta+e, X \in ℝ$, and $𝔼[e \mid X]=0$, then $𝔼\left[X^{2} e\right]=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼\vert e\vert \lt \infty$ and $𝔼\vert X^{2}e\vert \lt \infty$ (sufficiently $𝔼[e^{2}] \lt \infty$ and $𝔼[X^{4}] \lt \infty$) so that both the conditional expectation $𝔼[e \mid X]$ in the premise and the unconditional moment $𝔼[X^{2}e]$ in the conclusion exist as finite real numbers.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2083-2083; manuscript p. 59.

---

### Exercise 2.11

**Depends on:** Definition (2.18 linear projection model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.11** True or False. If $Y=X \beta+e, X \in ℝ$, and $𝔼[X e]=0$, then $𝔼\left[X^{2} e\right]=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼\vert Xe\vert \lt \infty$ and $𝔼\vert X^{2}e\vert \lt \infty$ (for instance $𝔼[Y^{2}] \lt \infty$ and $𝔼[X^{4}] \lt \infty$) so that both expectations $𝔼[X e]$ and $𝔼[X^{2}e]$ are finite and well-defined.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2085-2085; manuscript p. 59.

---

### Exercise 2.12

**Depends on:** Definition (2.15 linear CEF model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.12** True or False. If $Y=X^{\prime} \beta+e$ and $𝔼[e \mid X]=0$, then $e$ is independent of $X$.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2087-2087; manuscript p. 59.

---

### Exercise 2.13

**Depends on:** Definition (2.18 linear projection model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.13** True or False. If $Y=X^{\prime} \beta+e$ and $𝔼[X e]=0$, then $𝔼[e \mid X]=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼\vert e\vert \lt \infty$ and $𝔼\Vert Xe\Vert \lt \infty$ (e.g., `Assumption 2.1`) so both $𝔼[X e]$ and $𝔼[e \mid X]$ exist, with $𝔼[e \mid X] = 0$ interpreted $ℙ$-almost surely.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2089-2089; manuscript p. 59.

---

### Exercise 2.14

**Depends on:** Definition (2.15 linear CEF model), Definition 2.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.14** True or False. If $Y=X^{\prime} \beta+e, 𝔼[e \mid X]=0$, and $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$, then $e$ is independent of $X$.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2091-2091; manuscript p. 59.

---

### Exercise 2.15

**Depends on:** Definition (2.9 intercept-only model), Definition 2.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.15** Consider the intercept-only model $Y=\alpha+e$ with $\alpha$ the best linear predictor. Show that $\alpha=𝔼[Y]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼[Y^{2}] \lt \infty$ (`Assumption 2.1` for the constant regressor $X \equiv 1$) so that the mean squared prediction error $S(a) = 𝔼[(Y - a)^{2}]$ is finite on $ℝ$ (`Definition 2.5`).

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2093-2093; manuscript p. 59.

---

### Exercise 2.16

**Depends on:** Definition 2.5, Definition (2.6 conditional expectation from a density), Theorem 2.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.16** Let $X$ and $Y$ have the joint density $f(x, y)=\frac{3}{2}\left(x^{2}+y^{2}\right)$ on $0 \leq x \leq 1,0 \leq y \leq 1$. Compute the coefficients of the best linear predictor $Y=\alpha+\beta X+e$. Compute the conditional expectation $m(x)=$ $𝔼[Y \mid X=x]$. Are the best linear predictor and conditional expectation different?

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2095-2095; manuscript p. 59.

---

### Exercise 2.17

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.17** Let $X$ be a random variable with $\mu=𝔼[X]$ and $\sigma^{2}=\mathop{\mathrm{var}}\nolimits[X]$. Define

$$
    g\left(x, \mu, \sigma^{2}\right)=\binom{x-\mu}{(x-\mu)^{2}-\sigma^{2}} .
$$

Show that $𝔼[g(X, m, s)]=0$ if and only if $m=\mu$ and $s=\sigma^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼[X^{2}] \lt \infty$ so that $\mu = 𝔼[X] \in ℝ$, $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[X] \in [0, \infty)$, and $𝔼[g(X, m, s)] \in ℝ^{2}$ exist and are finite for all $(m, s) \in ℝ^{2}$; also note that in the displayed definition of $g(x, \mu, \sigma^{2})$, the symbols $(\mu, \sigma^{2})$ act as generic dummy arguments $(m, s) \in ℝ^{2}$, i.e., $g(x, m, s) := (x - m,\thinspace (x - m)^{2} - s)^{\prime}$.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2097-2103; manuscript p. 60.

---

### Exercise 2.18

**Depends on:** Definition 2.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.18** Suppose that $X=\left(1, X _ {2}, X _ {3}\right)$ where $X _ {3}=\alpha _ {1}+\alpha _ {2} X _ {2}$ is a linear function of $X _ {2}$.

(a) Show that $𝑸 _ {X X}=𝔼\left[X X^{\prime}\right]$ is not invertible.

(b) Use a linear transformation of $X$ to find an expression for the best linear predictor of $Y$ given $X$. (Be explicit, do not just use the generalized inverse formula.)

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret $X = (1, X _ {2}, X _ {3})^{\prime} \in ℝ^{3}$ as a ${3 \times 1}$ column vector (matching $𝑸 _ {XX} = 𝔼[XX^{\prime}] \in ℝ^{3 \times 3}$), and assume $𝔼[Y^{2}] \lt \infty$, $𝔼[X _ {2}^{2}] \lt \infty$, and $\mathop{\mathrm{var}}\nolimits[X _ {2}] \gt 0$ so that all second moments exist and the reduced regressor vector $(1, X _ {2})^{\prime}$ in part (b) has a nonsingular ${2 \times 2}$ second-moment matrix.

**Note.** The exact linear dependence in the question violates the positive-definiteness requirement in Assumption 2.1. Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2105-2109; manuscript p. 60.

---

### Exercise 2.19

**Depends on:** Definition (2.25 best linear approximation), Theorem 2.1, Theorem 2.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.19** Show (2.47)-(2.48), namely that for

$$
    d(\beta)=𝔼\left[\left(m(X)-X^{\prime} \beta\right)^{2}\right]
$$

then

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} d(b)=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X m(X)]=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] .
$$

**Referenced equations:**

$$
    \begin{aligned}
    \beta & =\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X m(X)]  \qquad (2.47)
    \end{aligned}
$$

$$
    \begin{aligned}
    & =\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] \qquad (2.48)
    \end{aligned}
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: To show $𝔼[X m(X)]=𝔼[X Y]$ use the law of iterated expectations.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume `Assumption 2.1` ($𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝑸 _ {XX} = 𝔼[XX^{\prime}] \gt 0$) so that $m(X) = 𝔼[Y \mid X] \in L^{2}(ℙ)$, $d(b) \lt \infty$ for all $b \in ℝ^{k}$, $𝔼\Vert XY\Vert \lt \infty$ for `Theorem 2.3`, and $(𝔼[XX^{\prime}])^{-1}$ exists uniquely.

**Note.** Asks for a derivation of the equivalence between linear approximation and linear prediction. Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2111-2121; manuscript p. 60.

---

### Exercise 2.20

**Depends on:** Definition (2.6 conditional expectation from a density)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.20** Verify that (2.57) holds with $m(X)$ defined in (2.6) when $(Y, X)$ have a joint density $f(y, x)$.

**Referenced equations:**

$$
    𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace Y]=𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace m(X)] . \qquad (2.57)
$$

$$
    m(x)=𝔼[Y \mid X=x]=\int _ {-\infty}^{\infty} y f _ {Y \mid X}(y \mid x) d y. \qquad (2.6)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y, X) \in ℝ \times ℝ^{k}$ has joint Lebesgue density $f(y, x) \ge 0$ satisfying $𝔼\vert Y\vert = \int _ {ℝ^{k}}\int _ {ℝ} \vert y\vert f(y, x)\thinspace dy\thinspace dx \lt \infty$, restrict $𝒳 \in ℬ(ℝ^{k})$ to Borel sets, and set $m(x) := 0$ on the $ℙ _ {X}$-null set $\lbrace x \in ℝ^{k} : f _ {X}(x) \in \lbrace0, \infty\rbrace \text{ or } \int _ {ℝ} \vert y\vert f(y, x)\thinspace dy = \infty\rbrace$.

**Note.** Asks for verification of the integral characterization in Theorem 2.13 in the joint-density case. Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2125-2125; manuscript p. 60.

---

### Exercise 2.21

**Depends on:** Result (2.24 omitted variable bias)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.21** Consider the short and long projections

$$
    \begin{gathered}
    Y=X \gamma _ {1}+e \cr
    Y=X \beta _ {1}+X^{2} \beta _ {2}+u
    \end{gathered}
$$

(a) Under what condition does $\gamma _ {1}=\beta _ {1}$ ?

(b) Take the long projection is $Y=X \theta _ {1}+X^{3} \theta _ {2}+v$. Is there a condition under which $\gamma _ {1}=\theta _ {1}$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Note that the displayed equations are no-intercept linear projections onto $X$, $(X, X^{2})^{\prime}$, and $(X, X^{3})^{\prime}$ respectively; for all three projections to be uniquely defined under `Assumption 2.1`, assume $𝔼[Y^{2}] \lt \infty$, $𝔼[X^{4}] \lt \infty$ and $𝔼[(X, X^{2})^{\prime}(X, X^{2})] \gt 0$ in part (a) ($X$ takes at least two distinct non-zero values with positive probability), and $𝔼[X^{6}] \lt \infty$ and $𝔼[(X, X^{3})^{\prime}(X, X^{3})] \gt 0$ in part (b) ($\vert X\vert$ is not $ℙ$-almost surely supported on $\lbrace0, c\rbrace$ for a single $c \ge 0$, where $X^{3} = c^{2}X$ would make $(X, X^{3})^{\prime}$ collinear).

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2127-2138; manuscript p. 60.

---

### Exercise 2.22

**Depends on:** Definition 2.3, Definition 2.4, Result (2.24 omitted variable bias)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.22** Take the homoskedastic model

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e \cr
    𝔼\left[e \mid X _ {1}, X _ {2}\right] & =0 \cr
    𝔼\left[e^{2} \mid X _ {1}, X _ {2}\right] & =\sigma^{2} \cr
    𝔼\left[X _ {2} \mid X _ {1}\right] & =\Gamma X _ {1} .
    \end{aligned}
$$

Assume ${\Gamma \neq 0}$. Suppose the parameter $\beta _ {1}$ is of interest. We know that the exclusion of $X _ {2}$ creates omited variable bias in the projection coefficient on $X _ {2}$. It also changes the equation error. Our question is: what is the effect on the homoskedasticity property of the induced equation error? Does the exclusion of $X _ {2}$ induce heteroskedasticity or not? Be specific.

**Note (printed slip).** The exercise says the exclusion of X₂ “creates omited variable bias in the projection coefficient on X₂”. With X₂ excluded, the coefficient that remains and carries the bias is the one on X₁ (the parameter of interest β₁); read “on X₁”.

**Note (addendum).** Mathematical completion (problem hypotheses): Complementing the printed-slip note ("coefficient on $X _ {1}$"), well-posedness of the short linear projection of $Y$ on $X _ {1}$ and of the conditional second moment of the induced short-regression error given $X _ {1}$ requires $𝔼\Vert X _ {1}\Vert^{2} \lt \infty$, $𝔼\Vert X _ {2}\Vert^{2} \lt \infty$ (which together with $𝔼[e^{2} \mid X _ {1}, X _ {2}] = \sigma^{2} \lt \infty$ imply $𝔼[Y^{2}] \lt \infty$), and $𝔼[X _ {1}X _ {1}^{\prime}] \gt 0$.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2140-2151; manuscript p. 60.
