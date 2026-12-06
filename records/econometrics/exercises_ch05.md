<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch05.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 12 entries (12 Exercise); 12 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 5.1

**Depends on:** Theorem 5.1, Definition (5.3 multivariate standard normal distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.1** Show that if $Q \sim \chi _ {r}^{2}$, then $𝔼[Q]=r$ and $\mathop{\mathrm{var}}\nolimits[Q]=2 r$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Use the representation $Q=\sum _ {i=1}^{n} Z _ {i}^{2}$ with $Z _ {i}$ independent $\mathrm{N}(0,1)$.

**Note (printed slip).** The hint prints the representation $Q=\sum _ {i=1}^{n} Z _ {i}^{2}$. Read $Q=\sum _ {i=1}^{r} Z _ {i}^{2}$: a $\chi _ {r}^{2}$ variable is the sum of squares of $r$ independent $\mathrm{N}(0,1)$ variables.

**Note (addendum).** Mathematical completion (problem hypotheses): Applying the sum-of-squares representation in the hint (with upper index $r$, as noted in the printed-slip remark) assumes integer degrees of freedom $r \in ℤ _ {\ge 1}$, whereas the general gamma-defined $\chi _ {r}^{2}$ distribution has finite mean $r$ and variance ${2}r$ for every real $r \gt 0$.

**Note.** Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 709-709; manuscript p. 153.

---

### Exercise 5.2

**Depends on:** Theorem 5.2, Definition (5.3 multivariate standard normal distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.2** Show that if $𝒆 \sim \mathrm{N}\left(0, 𝑰 _ {n} \sigma^{2}\right)$ and $𝑯^{\prime} 𝑯=𝑰 _ {n}$ then $𝒖=𝑯^{\prime} 𝒆 \sim \mathrm{N}\left(0, 𝑰 _ {n} \sigma^{2}\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$, $\sigma^{2} \ge 0$, and that $𝑯 \in ℝ^{n \times n}$ is both **square** (an $n \times m$ matrix with $m \lt n$ and $𝑯'𝑯 = 𝑰 _ {m}$ produces an $m$-vector in $\mathrm{N}(0, 𝑰 _ {m}\sigma^{2}){}$) and **deterministic**—or statistically independent of $𝒆$, e.g. $𝑯 = 𝑯(𝑿)$ conditional on $𝑿$ as used in `Theorem 5.7` (if $𝑯$ depends on $𝒆$, such as $H = \mathop{\mathrm{sgn}}\nolimits(e) \in \lbrace\pm 1\rbrace$ at $n = 1$, $H'H = 1$ holds yet $H'e = \vert e\vert$ is half-normal).

**Note.** Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 713-713; manuscript p. 153.

---

### Exercise 5.3

**Depends on:** Theorem 5.2, Definition (5.3 multivariate normal distribution)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.3** Show that if $𝒆 \sim \mathrm{N}(0, \Sigma)$ and $\Sigma=𝑨 𝑨^{\prime}$ then $𝒖=𝑨^{-1} 𝒆 \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {n}\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): For $𝑨^{-1}𝒆 \in ℝ^{n}$ to be well-defined ($n \ge 1$), assume $\Sigma \in ℝ^{n \times n}$ is strictly positive definite (${\Sigma \gt 0}$) and $𝑨 \in ℝ^{n \times n}$ is a deterministic **square nonsingular** matrix factor ($\det(𝑨) \ne 0$) satisfying $\Sigma = 𝑨𝑨'$.

**Note.** Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 715-715; manuscript p. 153.

---

### Exercise 5.4

**Depends on:** Definition (5.5 likelihood), Definition (5.5 normal regression likelihood and log-likelihood)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.4** Show that $\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} \ell _ {n}(\theta)=\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} L _ {n}(\theta)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\Theta$ is nonempty and $L _ {n} : \Theta \to (0, \infty)$ is strictly positive on $\Theta$ so $\ell _ {n}(\theta) = \log L _ {n}(\theta) \in ℝ$ is finite everywhere (or, if $L _ {n}(\theta) = 0$ is permitted on $\Theta$, adopt the extended-real convention $\log 0 := -\infty \in [-\infty, \infty){}$), and interpret equality of $\mathop{\mathrm{argmax}}\nolimits$ as equality of subsets of $\Theta$.

**Note.** Here θ denotes the parameter, Θ the parameter space, and ℓₙ the log of Lₙ as in Section 5.5. Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 717-717; manuscript p. 153.

---

### Exercise 5.5

**Depends on:** Theorem 5.2, Theorem 5.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.5** For the regression in-sample predicted values $\widehat{Y} _ {i}$ show that $\widehat{Y} _ {i} \mid 𝑿 \sim \mathrm{N}\left(X _ {i}^{\prime} \beta, \sigma^{2} h _ {i i}\right)$ where $h _ {i i}$ are the leverage values (3.40).

**Referenced equations:**

$$
    h _ {i i}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} . \qquad (3.40)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge k \ge 1$ mutually independent observations in `Definition (5.5 normal regression model)` with $\sigma^{2} \ge 0$, conditioned on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ ($𝑿'𝑿 \gt 0$) so both $\widehat{Y} _ {i} = X _ {i}'\widehat{\beta}$ and $h _ {i i} = X _ {i}'(𝑿'𝑿)^{-1}X _ {i}$ are well-defined (note that $h _ {i i} = 0$ can occur if $X _ {i} = 𝟎$, in which case $\mathrm{N}(0, 0)$ denotes the degenerate point mass at ${0}$).

**Note.** The in-sample fitted value uses the OLS coefficient vector. Equation (3.40) supplies the leverage. Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 719-719; manuscript p. 153.

---

### Exercise 5.6

**Depends on:** Theorem 5.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.6** In the normal regression model show that the leave-one out prediction errors $\widetilde{e} _ {i}$ and the standardized residuals $\overline{e} _ {i}$ are independent of $\widehat{\beta}$, conditional on $𝑿$.

**Referenced equations:**

$$
    \widetilde{𝒆}=𝑴^{\ast} \widehat{𝒆} . \qquad (3.45)
$$

$$
    \overline{𝒆}=\left(\bar{e} _ {1}, \ldots, \bar{e} _ {n}\right)^{\prime}=𝑴^{\ast 1 / 2} 𝑴𝒆 . \qquad (4.29)
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: Use (3.45) and (4.29).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \gt k \ge 1$ mutually independent observations in `Definition (5.5 normal regression model)` and condition on a design realization $𝑿$ satisfying both $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ and $h _ {ii} = X _ {i}'(𝑿'𝑿)^{-1}X _ {i} \lt 1$ for every $i \in \lbrace1, \dots, n\rbrace$ (equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-i)}) = k$ for every leave-one-out design matrix $𝑿 _ {(-i)}$, so the diagonal entries $(1 - h _ {i i})^{-1}$ and $(1 - h _ {i i})^{-1/2}$ of $𝑴^{\ast}$ and $𝑴^{\ast1/2}$ in (3.45) and (4.29) do not divide by zero).

**Note.** Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 721-721; manuscript p. 153.

---

### Exercise 5.7

**Depends on:** Theorem 5.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.7** In the normal regression model show that the robust covariance matrices $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0}, \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 1}$, $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2}$, and $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3}$ are independent of the OLS estimator $\widehat{\beta}$, conditional on $𝑿$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume mutually independent observations in `Definition (5.5 normal regression model)` with $n \gt k \ge 1$ (so the $(n - k)^{-1}$ degrees-of-freedom factor in $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC1}}$ is defined), conditioned on a design $𝑿$ satisfying $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (for $(𝑿'𝑿)^{-1}$) and $h _ {ii} \lt 1$ for all $i \in \lbrace1, \dots, n\rbrace$ (so the $(1 - h _ {i i})^{-1}$ and $(1 - h _ {i i})^{-2}$ weights in $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}}$ and $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}}$ are finite).

**Note.** The HC0–HC3 covariance estimators are defined in Chapter 4, Section 4.14. Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 725-725; manuscript p. 154.

---

### Exercise 5.8

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.8** Let $F(u)$ be the distribution function of a random variable $X$ whose density is symmetric about zero. (This includes the standard normal and the student $t$.) Show that $F(-u)=1-F(u)$.

**Note.** Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 727-727; manuscript p. 154.

---

### Exercise 5.9

**Depends on:** Definition (5.10 confidence interval and coverage probability), Theorem 5.11

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.9** Let $\widehat{C} _ {\beta}=[L, U]$ be a $1-\alpha$ confidence interval for $\beta$, and consider the transformation $\theta=g(\beta)$ where $g(\cdot)$ is monotonically increasing. Consider the confidence interval $\widehat{C} _ {\theta}=[g(L), g(U)]$ for $\theta$. Show that $ℙ\left[\theta \in \widehat{C} _ {\theta}\right]=ℙ\left[\beta \in \widehat{C} _ {\beta}\right]$. Use this result to develop a confidence interval for $\sigma$.

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret "monotonically increasing" as **strictly increasing** ($u \lt v \implies g(u) \lt g(v)$, `StrictMono` in `Mathlib`; for a merely nondecreasing constant function $g(u) \equiv c$, $\widehat{C} _ {\theta} = [c, c]$ gives $ℙ[\theta \in \widehat{C} _ {\theta}] = 1 \ne 1 - \alpha$) on an interval domain $D \subseteq ℝ$ containing $\beta$ and satisfying $ℙ(L \in D,\thinspace U \in D,\thinspace L \le U) = 1$; for the application to $\sigma = \sqrt{\sigma^{2}}$ via `Theorem 5.11`, assume $n \gt k \ge 1$, ${\sigma \gt 0}$, $\alpha \in (0, 1)$, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$ with $D = [0, \infty)$.

**Note.** Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 729-729; manuscript p. 154.

---

### Exercise 5.10

**Depends on:** Result (5.13 normal regression log-likelihood ratio), Definition (5.13 joint exclusion restriction)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.10** Show that the test "Reject $ℍ _ {0}$ if $\mathrm{LR} \geq c _ {1}$ " for LR defined in (5.18), and the test "Reject $ℍ _ {0}$ if $\mathrm{F} \geq c _ {2}$ " for F defined in (5.19), yield the same decisions if $c _ {2}=\left(\exp \left(c _ {1} / n\right)-1\right)(n-k) / q$. Does this mean that the two tests are equivalent?

**Referenced equations:**

$$
    \begin{aligned}
    \mathrm{LR} & =2\left(\ell _ {n}\left(\widehat{\beta}, \widehat{\sigma}^{2}\right)-\ell _ {n}\left(\widetilde{\beta} _ {1}, \widetilde{\sigma}^{2}\right)\right) \cr
    & =2\left(\left(-\frac{n}{2} \log \left(2 \pi \widehat{\sigma}^{2}\right)-\frac{n}{2}\right)-\left(-\frac{n}{2} \log \left(2 \pi \widetilde{\sigma}^{2}\right)-\frac{n}{2}\right)\right) \cr
    & =n \log \left(\frac{\widetilde{\sigma}^{2}}{\widehat{\sigma}^{2}}\right) . \qquad (5.18)
    \end{aligned}
$$

$$
    \mathrm{F}=\frac{\left(\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}\right) / q}{\widehat{\sigma}^{2} /(n-k)} . \qquad (5.19)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \gt k = k _ {1} + q$ with $q \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $c _ {1} \ge 0$, and strictly positive unconstrained residual variance $\widehat{\sigma}^{2} \gt 0$ (which holds almost surely under `Definition (5.5 normal regression model)` when $\sigma^{2} \gt 0$, preventing division by zero in $\widetilde{\sigma}^{2}/\widehat{\sigma}^{2}$ and in (5.19)).

**Note.** Asks for the equivalence accompanying (5.19). The two statistics are given by the cited displays. Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 731-731; manuscript p. 154.

---

### Exercise 5.11

**Depends on:** Definition (5.14 likelihood scores), Definition (5.5 normal regression model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.11** Show (5.20).

**Referenced equations:**

$$
    ℐ=\mathop{\mathrm{var}}\nolimits\left[\begin{array}{c}
    \frac{\partial}{\partial\beta}\ell(\beta,\sigma^{2})\cr
    \frac{\partial}{\partial\sigma^{2}}\ell(\beta,\sigma^{2})
    \end{array}\thinspace\middle\vert\thinspace 𝑿\right]
    =\left(\begin{array}{cc}
    \frac{1}{\sigma^{2}}𝑿^{\prime}𝑿 & 0\cr
    0 & \frac{2\sigma^{4}}{n}
    \end{array}\right) \qquad (5.20)
$$

**Note (printed slip).** Equation (5.20) as printed has $\frac{2 \sigma^{4}}{n}$ as the lower-right entry of the information matrix, which cannot be shown: the variance of the $\sigma^{2}$ score is $\frac{n}{2 \sigma^{4}}$. Read that entry as $\frac{n}{2 \sigma^{4}}$; the other three entries are as printed.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$ mutually independent observations in `Definition (5.5 normal regression model)` with $\sigma^{2} \gt 0$ (reading $\ell _ {n}(\beta, \sigma^{2})$ for $\ell(\beta, \sigma^{2})$ and $\frac{n}{2\sigma^{4}}$ for the lower-right entry of (5.20), as noted in the printed-slip remark).

**Note.** Asks for a proof of the information identity printed in (5.20). Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 733-733; manuscript p. 154.

---

### Exercise 5.12

**Depends on:** Theorem 5.7, Result (5.14 Cramér-Rao lower bound), Exercise 5.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.12** In the normal regression model let $s^{2}$ be the unbiased estimator of the error variance $\sigma^{2}$ from (4.31).

(a) Show that $\mathop{\mathrm{var}}\nolimits\left[s^{2}\right]=2 \sigma^{4} /(n-k)$.

(b) Show that $\mathop{\mathrm{var}}\nolimits\left[s^{2}\right]$ is strictly larger than the Cramér-Rao Lower Bound for $\sigma^{2}$.

**Referenced equations:**

$$
    s^{2}=\frac{1}{n-k} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} . \qquad (4.31)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume mutually independent observations in `Definition (5.5 normal regression model)` with $n \gt k$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, $\sigma^{2} \gt 0$, and **$k \ge 1$** for the strict inequality in part (b) (at $\sigma^{2} = 0$ both expressions equal ${0}$, and if $k = 0$ with no estimated regressors then $2\sigma^{4}/(n - k) = 2\sigma^{4}/n$ equals the Cramér–Rao bound).

**Note.** Asks for the variance and lower-bound comparison used at the end of Section 5.14. Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 735-739; manuscript p. 154.
