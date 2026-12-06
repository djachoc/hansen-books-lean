<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch15.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 5 entries (5 Exercise); 5 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 15.1

**Depends on:** Definition (15.2 weighted mean squared error)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.1** Let $\bar{X} _ {n}$ be the sample mean from a random sample. Consider the estimators $\widehat{\theta}=\bar{X} _ {n}$, $\widetilde{\theta}=\bar{X} _ {n}-c$, and $\bar{\theta}=c \bar{X} _ {n}$ for $0\lt c\lt1$.

(a) Calculate the bias and variance of the three estimators.

(b) Compare the estimators based on MSE.

**Note (addendum).** Mathematical completion (problem hypotheses): Implicitly assumes an i.i.d. scalar random sample $\lbrace X _ {1}, \dots, X _ {n}\rbrace$ of size $n \ge 1$ (`Definition 6.2`, $K = 1$) with finite target population mean $\theta = 𝔼[X _ {i}] \in ℝ$ and finite variance $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[X _ {i}] \in [0, \infty)$ ($\sigma^{2} \gt 0$ for strict variance comparisons), evaluated under scalar unweighted MSE $\mathop{\mathrm{mse}}\nolimits[\check{\theta}] = 𝔼[(\check{\theta} - \theta)^{2}]$ (`Definition 6.10`, `Theorem 6.5`).

**Note.** Section 15.10 Exercises. Source passage: Ch_15/Ch_15.md, lines 442-446; manuscript p. 314.

---

### Exercise 15.2

**Depends on:** Definition (15.2 weighted mean squared error), Result (15.2 weighted bias-variance decomposition)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.2** Let $\widehat{\theta}$ and $\widetilde{\theta}$ be two estimators. Suppose $\widehat{\theta}$ is unbiased. Suppose $\widetilde{\theta}$ is biased but has variance which is 0.09 less than $\widehat{\theta}$.

(a) If $\widetilde{\theta}$ has a bias of $-0.1$ which estimator is preferred based on MSE?

(b) Find the level of the bias of $\widetilde{\theta}$ at which the two estimators have the same MSE.

**Note (addendum).** Mathematical completion (problem hypotheses): Implicitly assumes scalar estimators $\widehat{\theta}, \widetilde{\theta}$ of a scalar parameter $\theta \in ℝ$ ($K = 1$, unweighted MSE as in `Definition 6.10` and `Theorem 6.5`) with finite second moments $𝔼[\widehat{\theta}^{2}] \lt \infty$ and $𝔼[\widetilde{\theta}^{2}] \lt \infty$, and $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] \ge 0.09$ so that $\mathop{\mathrm{var}}\nolimits[\widetilde{\theta}] = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}] - 0.09 \ge 0$ is non-negative.

**Note.** Section 15.10 Exercises. Source passage: Ch_15/Ch_15.md, lines 448-452; manuscript p. 314.

---

### Exercise 15.3

**Depends on:** Theorem 15.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.3** For scalar $X \sim \mathrm{\nobreakspace N}\left(\theta, \sigma^{2}\right)$ use Stein’s Lemma to calculate the following:

(a) $𝔼[g(X)(X-\theta)]$ for scalar continuous $g(x)$.

(b) $𝔼\left[X^{3}(X-\theta)\right]$.

(c) $𝔼[\sin (X)(X-\theta)]$.

(d) $𝔼[\exp (t X)(X-\theta)]$.

(e) $𝔼\left[\left(\frac{X}{1+X^{2}}\right)(X-\theta)\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\sigma^{2} \gt 0$ so $V^{-1} = (\sigma^{2})^{-1}$ in `Theorem 15.4` is well-defined (and $t \in ℝ$ in part (d)). In part (a), mere continuity of $g : ℝ \to ℝ$ (`Definition A.12`) is insufficient for Stein's Lemma (`Theorem 15.4`; Chen, Goldstein and Shao (2011, Lemma 2.1); Tsybakov (2009, Lemma 3.6))—for example, if $\theta = 0$, $\sigma^{2} = 1$, and $g$ is the continuous Cantor–Lebesgue singular function extended by ${0}$ on $(-\infty, 0]$ and ${1}$ on $[1, \infty)$ (Bass (2024, Theorem 14.16)), then $g^{\prime}(x) = 0$ Lebesgue-almost everywhere yet $g(X)X \ge X\mathbb{1}\lbrace X \ge 1\rbrace \ge 0$ gives $𝔼[g(X)X] \ge \int _ {1}^{\infty}x\phi(x)\thinspace dx = \phi(1) \gt 0$. Read $g$ locally absolutely continuous on $ℝ$ with $𝔼\vert g(X)\vert \lt \infty$ and $𝔼\vert g^{\prime}(X)\vert \lt \infty$ (all satisfied by the $C^{\infty}$ functions in parts (b)–(e)).

**Note.** Section 15.10 Exercises. Source passage: Ch_15/Ch_15.md, lines 454-464; manuscript p. 315.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (3) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

---

### Exercise 15.4

**Depends on:** Theorem 15.5, Theorem 15.1, Definition (15.4 James-Stein estimator), Theorem 15.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.4** Assume $\widehat{\theta} \sim \mathrm{N}(0, 𝑽)$. Calculate the following:

(a) $\lambda$.

(b) $J _ {K}$ in Theorem 15.5.

(c) $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]$.

(d) $\mathop{\mathrm{mse}}\nolimits\left[\widetilde{\theta} _ {\mathrm{JS}}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Implicitly requires $𝑽 \gt 0$ and $K \gt 2$ so that $\lambda = \theta^{\prime}𝑽^{-1}\theta$, $J _ {K}$ in `Theorem 15.5`, and $\mathop{\mathrm{mse}}\nolimits[\widetilde{\theta} _ {\mathrm{JS}}]$ in `Theorem 15.3` are well-defined and finite; in part (b), evaluating (15.7) at $\lambda = 0$ uses the power-series convention $0^{0} = 1$ for the $i = 0$ term (`Definition (3.19 non-central chi-square distribution)`).

**Note.** The quantity λ in part (a) is defined as θ′V⁻¹θ immediately after (15.3). Section 15.10 Exercises. Source passage: Ch_15/Ch_15.md, lines 466-474; manuscript p. 315.

---

### Exercise 15.5

**Depends on:** Definition (15.4 James-Stein estimator), Theorem 15.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.5** Bock (1975, Theorem A) established that for $X \sim \mathrm{\nobreakspace N}\left(\theta, 𝑰 _ {K}\right)$ then for any scalar function $g(x)$

$$
    𝔼\left[X h\left(X^{\prime} X\right)\right]=\theta 𝔼\left[h\left(Q _ {K+2}\right)\right]
$$

where $Q _ {K+2} \sim \chi _ {K+2}^{2}(\lambda)$. Assume $\widehat{\theta} \sim \mathrm{N}\left(\theta, 𝑰 _ {K}\right)$ and $\widetilde{\theta} _ {\mathrm{JS}}=\left(1-\frac{K-2}{\widehat{\theta}^{\prime} \widehat{\theta}}\right) \widehat{\theta}$.

(a) Use Bock’s result to calculate $𝔼\left[\frac{1}{\widehat{\theta}^{\prime} \widehat{\theta}} \widehat{\theta}\right]$. You can represent your answer using the function $J _ {K}$.

(b) Calculate the bias of $\widetilde{\theta} _ {\mathrm{JS}}$.

(c) Describe the bias. Is the estimator biased downwards, upwards, or towards zero?

**Note (printed slip).** The exercise says Bock’s identity holds “for any scalar function $g(x)$”, but the identity is written with $h$ on both sides. Read “for any scalar function $h$”.

**Note (addendum).** Mathematical completion (problem hypotheses): Implicitly assumes $K \gt 2$ so that $\widetilde{\theta} _ {\mathrm{JS}}$ and the inverse non-central chi-square moments are finite, with $\lambda = \theta^{\prime}\theta \ge 0$. In Bock (1975, Theorem A) (proved in companion `hansen_2022_econometrics :: Theorem 28.17`; correcting the printed slip $g(x)$ to $h(u){}$), assume $h : (0, \infty) \to ℝ$ is Borel measurable with $𝔼[\Vert X\Vert\thinspace\vert h(X^{\prime}X)\vert] \lt \infty$ and $𝔼\vert h(Q _ {K+2})\vert \lt \infty$; in part (a), 'the function $J _ {K}$' refers to the family $r \mapsto J _ {r} := 𝔼[Q _ {r}^{-1}]$ ($Q _ {r} \sim \chi^{2} _ {r}(\lambda)$, $r \gt 2$) of `Theorem 15.3` and `Theorem 15.5` indexed by degrees of freedom.

**Note.** Section 15.5 identifies λ as the noncentrality parameter. Part 1 of Theorem 15.3 defines J_K. Section 15.10 Exercises. Source passage: Ch_15/Ch_15.md, lines 476-488; manuscript p. 315.

**Note (references).** (1) Bock, Mary Ellen (1975): “Minimax estimators of the mean of a multivariate normal distribution,” *The Annals of Statistics*, 3, 209-218. · [DOI 10.1214/aos/1176343009](https://doi.org/10.1214/aos/1176343009) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
