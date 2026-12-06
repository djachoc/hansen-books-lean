<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch17.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 7 entries (7 Exercise); 7 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 17.1

**Depends on:** Definition (17.3 kernel density estimator), Definition 17.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.1** If $X^{\ast}$ is a random variable with density $\widehat{f}(x)$ from (17.2), show that

(a) $𝔼\left[X^{\ast}\right]=\bar{X} _ {n}$.

(b) $\mathop{\mathrm{var}}\nolimits\left[X^{\ast}\right]=\widehat{\sigma}^{2}+h^{2}$.

**Referenced equations:**

$$
    \widehat{f}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) . \qquad (17.2)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$, $h \gt 0$, $(X _ 1, \dots, X _ n) \in ℝ^n$ is treated as a fixed sample realization (so $𝔼[X^\ast]$ and $\mathop{\mathrm{var}}\nolimits[X^\ast]$ denote expectations with respect to the density $x \mapsto \widehat{f}(x)$ conditional on $X _ 1, \dots, X _ n$), $\bar{X} _ n = \frac{1}{n}\sum _ {i=1}^n X _ i$, and $\widehat{\sigma}^2 = \frac{1}{n}\sum _ {i=1}^n (X _ i - \bar{X} _ n)^2$ (`Definition 6.8`, with divisor $n$, not $n - 1$). In addition, assume $K$ is a normalized second-order kernel satisfying both `Definition 17.1` and `Definition 17.2` ($\int _ {-\infty}^\infty u^2 K(u)\thinspace du = 1$), which is omitted in (17.2) alone but required for part (b) as stated.

**Note.** The moments refer to a draw from the fitted density. The sample mean and the empirical variance with divisor n are the corresponding moments of the sample. Section 17.17 Exercises. Source passage: Ch_17/Ch_17.md, lines 727-731; manuscript p. 355.

---

### Exercise 17.2

**Depends on:** Definition (17.7 asymptotic integrated mean squared error)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.2** Show that (17.11) minimizes (17.10).

**Referenced equations:**

$$
    h _ {0}=\left(\frac{R _ {K}}{R\left(f^{\prime \prime}\right)}\right)^{1 / 5} n^{-1 / 5} . \qquad (17.11)
$$

$$
    \text { AIMSE }=\frac{1}{4} R\left(f^{\prime \prime}\right) h^{4}+\frac{R _ {K}}{n h} \qquad (17.10)
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: Differentiate (17.10) with respect to $h$ and set to 0. This is the first-order condition for optimization. Solve for $h$. Check the second-order condition to verify that this is a minimum.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$, $0 \lt R _ K \lt \infty$, and $0 \lt R(f'') \lt \infty$ (so the denominator in (17.11) is strictly positive), and minimize $\mathop{\mathrm{AIMSE}}\nolimits$ over the open half-line $h \in (0, \infty)$ (`Definition 17.3`).

**Note.** Asks for a proof of the bandwidth-minimization claim in Theorem 17.3. Section 17.17 Exercises. Source passage: Ch_17/Ch_17.md, lines 733-733; manuscript p. 355.

---

### Exercise 17.3

**Depends on:** Theorem 17.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.3** Suppose $f(x)$ is the uniform density on [0,1]. What does (17.11) suggest should be the optimal bandwidth $h$ ? How do you interpret this?

**Referenced equations:**

$$
    h _ {0}=\left(\frac{R _ {K}}{R\left(f^{\prime \prime}\right)}\right)^{1 / 5} n^{-1 / 5} . \qquad (17.11)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Here $f(x) = \mathbb{1} _ {[0, 1]}(x)$ (or $\mathbb{1} _ {(0, 1)}(x)$, `Definition 2.8`), $n \ge 1$, and $K$ is a normalized second-order kernel with $0 \lt R _ K \lt \infty$; note when examining $R(f'') = \int _ {-\infty}^\infty (f''(x))^2\thinspace dx$ in (17.11) whether $f''$ is evaluated classical-pointwise on $(0, 1) \cup (ℝ \setminus [0, 1])$ versus whether $f$ satisfies the global smoothness hypothesis of `Theorem 17.3` across the boundary jump points ${\lbrace0, 1\rbrace}$.

**Note.** Section 17.17 Exercises. Source passage: Ch_17/Ch_17.md, lines 737-737; manuscript p. 355.

---

### Exercise 17.4

**Depends on:** Result (17.3 rescaling kernels and observations)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.4** You estimate a density for expenditures measured in dollars, and then re-estimate measuring in millions of dollars, but use the same bandwidth $h$. How do you expect the density plot to change? What bandwidth should you use so that the density plots have the same shape?

**Note (addendum).** Mathematical completion (problem hypotheses): Let $X _ 1, \dots, X _ n$ ($n \ge 1$) denote expenditures in dollars with density $f _ X$ and let $Y _ i = c X _ i$ with $c = 10^{-6} \gt 0$ denote expenditures in millions of dollars, with both kernel density estimators computed from (17.2) using the same kernel $K$ satisfying `Definition 17.1` and initial bandwidth $h \gt 0$.

**Note.** Section 17.17 Exercises. Source passage: Ch_17/Ch_17.md, lines 739-739; manuscript p. 355.

---

### Exercise 17.5

**Depends on:** Definition (17.3 kernel density estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.5** You have a sample of wages for 1000 men and 1000 women. You estimate the density functions $\widehat{f} _ {m}(x)$ and $\widehat{f} _ {w}(x)$ for the two groups using the same bandwidth $h$. You then take the average $\widehat{f}(x)=\left(\widehat{f} _ {m}(x)+\widehat{f} _ {w}(x)\right) / 2$. How does this compare to applying the density estimator to the combined sample?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\widehat{f} _ m(x)$, $\widehat{f} _ w(x)$, and the combined-sample density estimator on all ${2000}$ observations are all computed from (17.2) using the same kernel function $K$, and distinguish in the comparison whether the combined-sample estimator is evaluated at the same fixed bandwidth $h \gt 0$ or at a sample-size-adjusted bandwidth.

**Note.** Section 17.17 Exercises. Source passage: Ch_17/Ch_17.md, lines 741-741; manuscript p. 355.

---

### Exercise 17.6

**Depends on:** Result (17.7 optimal bandwidth and convergence rates)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.6** You increase your sample from $n=1000$ to $n=2000$. For univariate density estimation, how does the AIMSE-optimal bandwidth change? If the sample increases from $n=1000$ to $n=10,000$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume all samples are drawn i.i.d. from the same underlying density $f$ satisfying the hypotheses of `Theorem 17.3` with $0 \lt R(f'') \lt \infty$, and are estimated using the same normalized second-order kernel $K$ with $0 \lt R _ K \lt \infty$.

**Note.** Section 17.17 Exercises. Source passage: Ch_17/Ch_17.md, lines 743-743; manuscript p. 355.

---

### Exercise 17.7

**Depends on:** Definition (17.6 kernel variance estimators and standard errors), Definition (17.3 kernel density estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.7** Using the asymptotic formula (17.9) to calculate standard errors $s(x)$ for $\widehat{f}(x)$, find an expression which indicates when $\widehat{f}(x)-2 s(x)\lt0$, which means that the asymptotic 95\% confidence interval contains negative values. For what values of $x$ is this likely (that is, around the mode or towards the tails)? If you generate a plot of $\widehat{f}(x)$ with confidence bands, and the latter include negative values, how should you interpret this?

**Referenced equations:**

$$
    \widehat{V} _ {\widehat{f}}(x)=\frac{\widehat{f}(x) R _ {K}}{n h} . \qquad (17.9)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$, $h \gt 0$, and $K$ satisfies `Definition 17.1` so that $\widehat{f}(x) \ge 0$ and $R _ K \gt 0$, making $s(x) = \widehat{V} _ {\widehat{f}}(x)^{1/2} = (\widehat{f}(x)R _ K / (nh))^{1/2}$ well-defined and nonnegative. Note also the boundary case $\widehat{f}(x) = 0$ (which occurs outside the union of observation windows for compactly supported kernels, whereas $\widehat{f}(x) \gt 0$ everywhere for the Gaussian kernel): when $\widehat{f}(x) = 0$, $s(x) = 0$ and $\widehat{f}(x) - 2s(x) = 0$, so strict inequality $\widehat{f}(x) - 2s(x) \lt 0$ requires distinguishing $\widehat{f}(x) \gt 0$ from $\widehat{f}(x) = 0$.

**Note.** Section 17.17 Exercises. Source passage: Ch_17/Ch_17.md, lines 745-745; manuscript p. 355.
