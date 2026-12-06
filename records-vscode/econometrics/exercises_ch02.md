<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch02.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 22 entries (22 Exercise); 22 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 2.1

**Depends on:** Theorem 2.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.1** Find $\mathbb{E}\left[\mathbb{E}\left[\mathbb{E}\left[Y \mid X_{1}, X_{2}, X_{3}\right] \mid X_{1}, X_{2}\right] \mid X_{1}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): For the nested conditional expectations to exist via `Theorem 2.13` and `Theorem 2.2`, assume $\mathbb{E}|Y| < \infty$ on $(\Omega, \mathcal{F}, \mathbb{P})$, with equality of conditional expectations understood $\mathbb{P}$-almost surely.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2044-2044; manuscript p. 58.

---

### Exercise 2.2

**Depends on:** Theorem 2.1, Theorem 2.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.2** If $\mathbb{E}[Y \mid X]=a+b X$, find $\mathbb{E}[Y X]$ as a function of moments of $X$.

**Note (addendum).** Mathematical completion (problem hypotheses): For $\mathbb{E}[Y \mid X]$, $\mathbb{E}[YX]$, and the resulting moments of $X$ to exist and satisfy `Theorem 2.3`, assume $\mathbb{E}|Y| < \infty$, $\mathbb{E}|YX| < \infty$, and $\mathbb{E}[X^{2}] < \infty$ (sufficiently $\mathbb{E}[Y^{2}] < \infty$ and $\mathbb{E}[X^{2}] < \infty$).

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2046-2046; manuscript p. 58.

---

### Exercise 2.3

**Depends on:** Definition (2.8 CEF error), Theorem 2.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.3** Prove Theorem 2.4.4 using the law of iterated expectations.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}|Y| < \infty$, $h : \mathbb{R}^{k} \to \mathbb{R}$ is Borel-measurable, and $\mathbb{E}|h(X)e| < \infty$ (note that pulling $h(X)$ outside $\mathbb{E}[h(X)e \mid X]$ invokes the general product-integrability form of `Theorem 2.3` under $\mathbb{E}|e| < \infty$ and $\mathbb{E}|h(X)e| < \infty$, without requiring $\mathbb{E}|h(X)| < \infty$).

**Note.** Asks for a proof of part 4 of Theorem 2.4, printed as “Theorem 2.4.4”. Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2048-2048; manuscript p. 58.

---

### Exercise 2.4

**Depends on:** Definition (2.5 conditional expectation function), Definition 2.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.4** Suppose that the random variables $Y$ and $X$ only take the values 0 and 1, and have the following joint probability distribution

|  | $X=0$ | $X=1$ |
| :--- | :--- | :--- |
| $Y=0$ | .1 | .2 |
| $Y=1$ | .4 | .3 |

Find $\mathbb{E}[Y \mid X], \mathbb{E}\left[Y^{2} \mid X\right]$, and $\operatorname{var}[Y \mid X]$ for $X=0$ and $X=1$.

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

**Note (addendum).** Mathematical completion (problem hypotheses): Applying squared-error prediction (`Theorem 2.7`) to the target variable $W := e^{2}$ in parts (a) and (c) requires finite fourth moment $\mathbb{E}[Y^{4}] < \infty$ (equivalently $\mathbb{E}|Y| < \infty$ and $\mathbb{E}[e^{4}] < \infty$ via `Theorem 2.4` part 3 at $r = 4$) so that $\mathbb{E}[(e^{2} - \sigma^{2}(X))^{2}] < \infty$, with candidate predictors $h : \mathbb{R}^{k} \to \mathbb{R}$ restricted to Borel-measurable functions.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2059-2065; manuscript p. 59.

---

### Exercise 2.6

**Depends on:** Definition (2.8 CEF error), Definition (2.10 regression variance), Theorem 2.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.6** Use $Y=m(X)+e$ to show that $\operatorname{var}[Y]=\operatorname{var}[m(X)]+\sigma^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}[Y^{2}] < \infty$ so that $m(X) = \mathbb{E}[Y \mid X] \in L^{2}(\mathbb{P})$ (`Result (Conditional Expectation Inequality B.29)`), $\sigma^{2} = \operatorname{var}[e] < \infty$ (`Theorem 2.5`), and $\operatorname{var}[Y] < \infty$ are all finite and well-defined.

**Note.** Asks for the unconditional variance decomposition using the CEF and its error. Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2067-2067; manuscript p. 59.

---

### Exercise 2.7

**Depends on:** Definition 2.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.7** Show that the conditional variance can be written as $\sigma^{2}(X)=\mathbb{E}\left[Y^{2} \mid X\right]-(\mathbb{E}[Y \mid X])^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}[Y^{2}] < \infty$ (`Definition 2.1`) so that both $\mathbb{E}[Y^{2} \mid X] \in L^{1}(\mathbb{P})$ and $(\mathbb{E}[Y \mid X])^{2} \in L^{1}(\mathbb{P})$ are $\mathbb{P}$-almost surely finite (avoiding $\infty - \infty$), with the identity understood $\mathbb{P}$-almost surely.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2069-2069; manuscript p. 59.

---

### Exercise 2.8

**Depends on:** Definition 2.1, Definition (2.15 linear CEF model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.8** Suppose that $Y$ is discrete-valued, taking values only on the non-negative integers, and the conditional distribution of $Y$ given $X=x$ is Poisson:

$$
\mathbb{P}[Y=j \mid X=x]=\frac{\exp \left(-x^{\prime} \beta\right)\left(x^{\prime} \beta\right)^{j}}{j!}, \quad j=0,1,2, \ldots
$$

Compute $\mathbb{E}[Y \mid X]$ and $\operatorname{var}[Y \mid X]$. Does this justify a linear regression model of the form $Y=X^{\prime} \beta+e$ ?

**Hint (unverified, from source exercise, not a proof):**
Hint: If $\mathbb{P}[Y=j]=\frac{\exp (-\lambda) \lambda^{j}}{j!}$ then $\mathbb{E}[Y]=\lambda$ and $\operatorname{var}[Y]=\lambda$.

**Note (addendum).** Mathematical completion (problem hypotheses): For the displayed conditional Poisson mass function $\mathbb{P}[Y = j \mid X = x] = \exp(-x^{\prime}\beta)(x^{\prime}\beta)^{j}/j!$ ($j = 0, 1, 2, \ldots$) to be nonnegative and sum to $1$, the support of $X$ and parameter $\beta \in \mathbb{R}^{k}$ must satisfy $X^{\prime}\beta > 0$ $\mathbb{P}$-almost surely (or $X^{\prime}\beta \ge 0$ $\mathbb{P}$-a.s. under the convention $0^{0} := 1$ at $x^{\prime}\beta = 0$; if $x^{\prime}\beta < 0$, odd-$j$ probabilities are strictly negative!), together with $\mathbb{E}[X^{\prime}\beta] < \infty$ so $\mathbb{E}|Y| < \infty$.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2071-2077; manuscript p. 59.

---

### Exercise 2.9

**Depends on:** Definition (2.17 saturated dummy variable regression model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.9** Suppose you have two regressors: $X_{1}$ is binary (takes values 0 and 1) and $X_{2}$ is categorical with 3 categories $(A, B, C)$. Write $\mathbb{E}\left[Y \mid X_{1}, X_{2}\right]$ as a linear regression.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}|Y| < \infty$ so $\mathbb{E}[Y \mid X_{1}, X_{2}]$ exists (`Theorem 2.13`), and for unique identification of all coefficients in the saturated linear regression representation, assume all six joint cells $(x_{1}, x_{2}) \in \{0, 1\} \times \{A, B, C\}$ have strictly positive probability $\mathbb{P}[X_{1} = x_{1}, X_{2} = x_{2}] > 0$.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2081-2081; manuscript p. 59.

---

### Exercise 2.10

**Depends on:** Definition (2.15 linear CEF model), Theorem 2.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.10** True or False. If $Y=X \beta+e, X \in \mathbb{R}$, and $\mathbb{E}[e \mid X]=0$, then $\mathbb{E}\left[X^{2} e\right]=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}|e| < \infty$ and $\mathbb{E}|X^{2}e| < \infty$ (sufficiently $\mathbb{E}[e^{2}] < \infty$ and $\mathbb{E}[X^{4}] < \infty$) so that both the conditional expectation $\mathbb{E}[e \mid X]$ in the premise and the unconditional moment $\mathbb{E}[X^{2}e]$ in the conclusion exist as finite real numbers.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2083-2083; manuscript p. 59.

---

### Exercise 2.11

**Depends on:** Definition (2.18 linear projection model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.11** True or False. If $Y=X \beta+e, X \in \mathbb{R}$, and $\mathbb{E}[X e]=0$, then $\mathbb{E}\left[X^{2} e\right]=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}|Xe| < \infty$ and $\mathbb{E}|X^{2}e| < \infty$ (for instance $\mathbb{E}[Y^{2}] < \infty$ and $\mathbb{E}[X^{4}] < \infty$) so that both expectations $\mathbb{E}[Xe]$ and $\mathbb{E}[X^{2}e]$ are finite and well-defined.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2085-2085; manuscript p. 59.

---

### Exercise 2.12

**Depends on:** Definition (2.15 linear CEF model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.12** True or False. If $Y=X^{\prime} \beta+e$ and $\mathbb{E}[e \mid X]=0$, then $e$ is independent of $X$.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2087-2087; manuscript p. 59.

---

### Exercise 2.13

**Depends on:** Definition (2.18 linear projection model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.13** True or False. If $Y=X^{\prime} \beta+e$ and $\mathbb{E}[X e]=0$, then $\mathbb{E}[e \mid X]=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}|e| < \infty$ and $\mathbb{E}\|Xe\| < \infty$ (e.g., `Assumption 2.1`) so both $\mathbb{E}[Xe]$ and $\mathbb{E}[e \mid X]$ exist, with $\mathbb{E}[e \mid X] = 0$ interpreted $\mathbb{P}$-almost surely.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2089-2089; manuscript p. 59.

---

### Exercise 2.14

**Depends on:** Definition (2.15 linear CEF model), Definition 2.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.14** True or False. If $Y=X^{\prime} \beta+e, \mathbb{E}[e \mid X]=0$, and $\mathbb{E}\left[e^{2} \mid X\right]=\sigma^{2}$, then $e$ is independent of $X$.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2091-2091; manuscript p. 59.

---

### Exercise 2.15

**Depends on:** Definition (2.9 intercept-only model), Definition 2.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.15** Consider the intercept-only model $Y=\alpha+e$ with $\alpha$ the best linear predictor. Show that $\alpha=\mathbb{E}[Y]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}[Y^{2}] < \infty$ (`Assumption 2.1` for the constant regressor $X \equiv 1$) so that the mean squared prediction error $S(a) = \mathbb{E}[(Y - a)^{2}]$ is finite on $\mathbb{R}$ (`Definition 2.5`).

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2093-2093; manuscript p. 59.

---

### Exercise 2.16

**Depends on:** Definition 2.5, Definition (2.6 conditional expectation from a density), Theorem 2.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.16** Let $X$ and $Y$ have the joint density $f(x, y)=\frac{3}{2}\left(x^{2}+y^{2}\right)$ on $0 \leq x \leq 1,0 \leq y \leq 1$. Compute the coefficients of the best linear predictor $Y=\alpha+\beta X+e$. Compute the conditional expectation $m(x)=$ $\mathbb{E}[Y \mid X=x]$. Are the best linear predictor and conditional expectation different?

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2095-2095; manuscript p. 59.

---

### Exercise 2.17

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.17** Let $X$ be a random variable with $\mu=\mathbb{E}[X]$ and $\sigma^{2}=\operatorname{var}[X]$. Define

$$
g\left(x, \mu, \sigma^{2}\right)=\binom{x-\mu}{(x-\mu)^{2}-\sigma^{2}} .
$$

Show that $\mathbb{E}[g(X, m, s)]=0$ if and only if $m=\mu$ and $s=\sigma^{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathbb{E}[X^{2}] < \infty$ so that $\mu = \mathbb{E}[X] \in \mathbb{R}$, $\sigma^{2} = \operatorname{var}[X] \in [0, \infty)$, and $\mathbb{E}[g(X, m, s)] \in \mathbb{R}^{2}$ exist and are finite for all $(m, s) \in \mathbb{R}^{2}$; also note that in the displayed definition of $g(x, \mu, \sigma^{2})$, the symbols $(\mu, \sigma^{2})$ act as generic dummy arguments $(m, s) \in \mathbb{R}^{2}$, i.e., $g(x, m, s) := (x - m,\, (x - m)^{2} - s)^{\prime}$.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2097-2103; manuscript p. 60.

---

### Exercise 2.18

**Depends on:** Definition 2.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.18** Suppose that $X=\left(1, X_{2}, X_{3}\right)$ where $X_{3}=\alpha_{1}+\alpha_{2} X_{2}$ is a linear function of $X_{2}$.

(a) Show that $\boldsymbol{Q}_{X X}=\mathbb{E}\left[X X^{\prime}\right]$ is not invertible.

(b) Use a linear transformation of $X$ to find an expression for the best linear predictor of $Y$ given $X$. (Be explicit, do not just use the generalized inverse formula.)

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret $X = (1, X_{2}, X_{3})^{\prime} \in \mathbb{R}^{3}$ as a $3 \times 1$ column vector (matching $\boldsymbol{Q}_{XX} = \mathbb{E}[XX^{\prime}] \in \mathbb{R}^{3 \times 3}$), and assume $\mathbb{E}[Y^{2}] < \infty$, $\mathbb{E}[X_{2}^{2}] < \infty$, and $\operatorname{var}[X_{2}] > 0$ so that all second moments exist and the reduced regressor vector $(1, X_{2})^{\prime}$ in part (b) has a nonsingular $2 \times 2$ second-moment matrix.

**Note.** The exact linear dependence in the question violates the positive-definiteness requirement in Assumption 2.1. Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2105-2109; manuscript p. 60.

---

### Exercise 2.19

**Depends on:** Definition (2.25 best linear approximation), Theorem 2.1, Theorem 2.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.19** Show (2.47)-(2.48), namely that for

$$
d(\beta)=\mathbb{E}\left[\left(m(X)-X^{\prime} \beta\right)^{2}\right]
$$

then

$$
\beta=\underset{b \in \mathbb{R}^{k}}{\operatorname{argmin}} d(b)=\left(\mathbb{E}\left[X X^{\prime}\right]\right)^{-1} \mathbb{E}[X m(X)]=\left(\mathbb{E}\left[X X^{\prime}\right]\right)^{-1} \mathbb{E}[X Y] .
$$

**Referenced equations:**

$$
\begin{aligned}
\beta & =\left(\mathbb{E}\left[X X^{\prime}\right]\right)^{-1} \mathbb{E}[X m(X)]  \tag{2.47}
\end{aligned}
$$

$$
\begin{aligned}
& =\left(\mathbb{E}\left[X X^{\prime}\right]\right)^{-1} \mathbb{E}[X Y] \tag{2.48}
\end{aligned}
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: To show $\mathbb{E}[X m(X)]=\mathbb{E}[X Y]$ use the law of iterated expectations.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume `Assumption 2.1` ($\mathbb{E}[Y^{2}] < \infty$, $\mathbb{E}\|X\|^{2} < \infty$, and $\boldsymbol{Q}_{XX} = \mathbb{E}[XX^{\prime}] > 0$) so that $m(X) = \mathbb{E}[Y \mid X] \in L^{2}(\mathbb{P})$, $d(b) < \infty$ for all $b \in \mathbb{R}^{k}$, $\mathbb{E}\|XY\| < \infty$ for `Theorem 2.3`, and $(\mathbb{E}[XX^{\prime}])^{-1}$ exists uniquely.

**Note.** Asks for a derivation of the equivalence between linear approximation and linear prediction. Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2111-2121; manuscript p. 60.

---

### Exercise 2.20

**Depends on:** Definition (2.6 conditional expectation from a density)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.20** Verify that (2.57) holds with $m(X)$ defined in (2.6) when $(Y, X)$ have a joint density $f(y, x)$.

**Referenced equations:**

$$
\mathbb{E}[\mathbb{1}\{X \in \mathscr{X}\} Y]=\mathbb{E}[\mathbb{1}\{X \in \mathscr{X}\} m(X)] . \tag{2.57}
$$

$$
m(x)=\mathbb{E}[Y \mid X=x]=\int_{-\infty}^{\infty} y f_{Y \mid X}(y \mid x) d y. \tag{2.6}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y, X) \in \mathbb{R} \times \mathbb{R}^{k}$ has joint Lebesgue density $f(y, x) \ge 0$ satisfying $\mathbb{E}|Y| = \int_{\mathbb{R}^{k}}\int_{\mathbb{R}} |y|f(y, x)\,dy\,dx < \infty$, restrict $\mathscr{X} \in \mathcal{B}(\mathbb{R}^{k})$ to Borel sets, and set $m(x) := 0$ on the $\mathbb{P}_{X}$-null set $\{x \in \mathbb{R}^{k} : f_{X}(x) \in \{0, \infty\} \text{ or } \int_{\mathbb{R}} |y|f(y, x)\,dy = \infty\}$.

**Note.** Asks for verification of the integral characterization in Theorem 2.13 in the joint-density case. Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2125-2125; manuscript p. 60.

---

### Exercise 2.21

**Depends on:** Result (2.24 omitted variable bias)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.21** Consider the short and long projections

$$
\begin{gathered}
Y=X \gamma_{1}+e \\
Y=X \beta_{1}+X^{2} \beta_{2}+u
\end{gathered}
$$

(a) Under what condition does $\gamma_{1}=\beta_{1}$ ?

(b) Take the long projection is $Y=X \theta_{1}+X^{3} \theta_{2}+v$. Is there a condition under which $\gamma_{1}=\theta_{1}$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Note that the displayed equations are no-intercept linear projections onto $X$, $(X, X^{2})^{\prime}$, and $(X, X^{3})^{\prime}$ respectively; for all three projections to be uniquely defined under `Assumption 2.1`, assume $\mathbb{E}[Y^{2}] < \infty$, $\mathbb{E}[X^{4}] < \infty$ and $\mathbb{E}[(X, X^{2})^{\prime}(X, X^{2})] > 0$ in part (a) ($X$ takes at least two distinct non-zero values with positive probability), and $\mathbb{E}[X^{6}] < \infty$ and $\mathbb{E}[(X, X^{3})^{\prime}(X, X^{3})] > 0$ in part (b) ($|X|$ is not $\mathbb{P}$-almost surely supported on $\{0, c\}$ for a single $c \ge 0$, where $X^{3} = c^{2}X$ would make $(X, X^{3})^{\prime}$ collinear).

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2127-2138; manuscript p. 60.

---

### Exercise 2.22

**Depends on:** Definition 2.3, Definition 2.4, Result (2.24 omitted variable bias)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 2.22** Take the homoskedastic model

$$
\begin{aligned}
Y & =X_{1}^{\prime} \beta_{1}+X_{2}^{\prime} \beta_{2}+e \\
\mathbb{E}\left[e \mid X_{1}, X_{2}\right] & =0 \\
\mathbb{E}\left[e^{2} \mid X_{1}, X_{2}\right] & =\sigma^{2} \\
\mathbb{E}\left[X_{2} \mid X_{1}\right] & =\Gamma X_{1} .
\end{aligned}
$$

Assume $\Gamma \neq 0$. Suppose the parameter $\beta_{1}$ is of interest. We know that the exclusion of $X_{2}$ creates omited variable bias in the projection coefficient on $X_{2}$. It also changes the equation error. Our question is: what is the effect on the homoskedasticity property of the induced equation error? Does the exclusion of $X_{2}$ induce heteroskedasticity or not? Be specific.

**Note (printed slip).** The exercise says the exclusion of X₂ “creates omited variable bias in the projection coefficient on X₂”. With X₂ excluded, the coefficient that remains and carries the bias is the one on X₁ (the parameter of interest β₁); read “on X₁”.

**Note (addendum).** Mathematical completion (problem hypotheses): Complementing the printed-slip note ("coefficient on $X_{1}$"), well-posedness of the short linear projection of $Y$ on $X_{1}$ and of the conditional second moment of the induced short-regression error given $X_{1}$ requires $\mathbb{E}\|X_{1}\|^{2} < \infty$, $\mathbb{E}\|X_{2}\|^{2} < \infty$ (which together with $\mathbb{E}[e^{2} \mid X_{1}, X_{2}] = \sigma^{2} < \infty$ imply $\mathbb{E}[Y^{2}] < \infty$), and $\mathbb{E}[X_{1}X_{1}^{\prime}] > 0$.

**Note.** Section 2.34 Exercises. Source passage: Ch_02/Ch_02.md, lines 2140-2151; manuscript p. 60.
