<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch08.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 7 entries (7 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (8.3 normal sample mean)

**Depends on:** Definition (8.3 centered and scaled sample mean)

**Statement.**
In most cases it is effectively impossible to calculate the exact distribution of $Z _ {n}$ even when $F$ is known, but there are some exceptions. The first (and notable) exception is when $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$. In this case we know that $Z _ {n} \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$. Since this distribution is not changing with $n$, it means that $\mathrm{N}\left(0, \sigma^{2}\right)$ is the asymptotic distribution of $Z _ {n}$.

**Note (addendum).** Mathematical completion: Exact finite-sample normality $Z _ n \sim \mathrm{N}(0, \sigma^2)$ requires $X _ 1, \dots, X _ n$ ($n \ge 1$) to be mutually independent as well as $\mathrm{N}(\mu, \sigma^2)$-distributed (if $X _ 1 = \dots = X _ n \sim \mathrm{N}(\mu, \sigma^2)$, then $Z _ n = \sqrt{n}(X _ 1 - \mu) \sim \mathrm{N}(0, n\sigma^2)$ fails to stabilize). Under i.i.d. sampling, stacking $X = (X _ 1, \dots, X _ n)^{\prime} \sim \mathrm{N}(\mu 𝟏 _ n, \sigma^2 𝑰 _ n)$ (`Definition 5.5`) and applying `Theorem 5.15` with $𝑩 = n^{-1/2}𝟏 _ n^{\prime}$ (or Bass (2024, Proposition 21.41)) gives $Z _ n \sim \mathrm{N}(0, \sigma^2)$ for every $n \ge 1$, so $G _ n(u) = G(u)$ for all $u \in ℝ$ and $Z _ n \xrightarrow{d} \mathrm{N}(0, \sigma^2)$ trivially.

**Note.** Section 8.3 Sample Mean. Source passage: Ch_08/Ch_08.md, lines 33-33; manuscript p. 166.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Example (8.3 chi-square sample mean)

**Depends on:** Definition (8.3 centered and scaled sample mean)

**Statement.**
A case where we can calculate the exact distribution of $Z _ {n}$ is when $X \sim \chi _ {1}^{2}$. In this case the sum $\sum _ {i=1}^{n} X _ {i}$ has an exact chi-square distribution. The distribution of $Z _ {n}$ takes the known form $\sqrt{n}\left(\chi _ {n}^{2} / n-1\right)$. We display this distribution function in Figure 8.1 for $n=3,10$, and 100. We also display the N(0,2), which has the same mean and variance. We see that the distribution of $Z _ {n}$ is very different from the normal for small $n$, but as $n$ increases the distribution approaches the N(0,2) distribution. For $n=100$ it appears to be quite close. This plot provide the intriguing suggestion that the asymptotic distribution of $Z _ {n}$ is normal. In the following sections we provide further evidence.

*[Figure 8.1: image not reproduced; see manuscript p. 167.]*

Figure 8.1: Convergence of Sample Mean with Chi-Square Variables

**Note (addendum).** Mathematical completion: Assume $X _ 1, \dots, X _ n$ are i.i.d. $\chi _ 1^2$ random variables ($X _ i \stackrel{d}{=} W _ i^2$ with $W _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1){}$), so $\mu = 𝔼[W _ 1^2] = 1$ (`Theorem 5.5`), $\sigma^2 = 𝔼[W _ 1^4] - 1^2 = 3 - 1 = 2$ (`Theorem 5.6`), and $\sum _ {i=1}^n X _ i \stackrel{d}{=} \sum _ {i=1}^n W _ i^2 \sim \chi _ n^2$. Analytically, for any fixed $t \in ℝ$ and $n \gt 4t^2$ (so $\vert2t/\sqrt{n}\vert \lt 1$), the MGF of $Z _ n = \sqrt{n}(\chi _ n^2/n - 1)$ is $M _ n(t) = e^{-t\sqrt{n}}(1 - 2t/\sqrt{n})^{-n/2} = \exp\left(-t\sqrt{n} - \frac{n}{2}\log(1 - \frac{2t}{\sqrt{n}})\right) = \exp(t^2 + O(n^{-1/2})) \to \exp(t^2)$, the MGF of $\mathrm{N}(0, 2)$ (`Theorem 5.3`), confirming $Z _ n \xrightarrow{d} \mathrm{N}(0, 2)$ by `Theorem 8.1`.

**Note.** Figure 8.1 appears on folio 167. Its caption follows the illustration here. Section 8.3 Sample Mean. Source passage: Ch_08/Ch_08.md, lines 35-35, 65-67; manuscript p. 166-167.

---

### Example (8.7 exponential sample mean)

**Depends on:** Theorem 8.3, Definition (8.7 approximate normal distribution of the sample mean)

**Statement.**
**Example**: If $X \sim \mathop{\mathrm{exponential}}\nolimits(\lambda)$ then $\bar{X} _ {n} \underset{a}{\sim} \mathrm{\nobreakspace N}\left(\lambda, \lambda^{2} / n\right)$. Furthermore, if $\lambda=5$ and $n=100, \bar{X} _ {n} \underset{a}{\sim} \mathrm{N}(5,1/4)$.

**Note (addendum).** Mathematical completion: Assume $X _ 1, \dots, X _ n$ are i.i.d. with scale parameter ${\lambda \gt 0}$. Note that this textbook parameterizes $\mathop{\mathrm{exponential}}\nolimits(\lambda)$ by scale (mean) with density $f(x) = \lambda^{-1}\exp(-x/\lambda)\mathbb{1}\lbrace x \gt 0\rbrace$, so $\mu = 𝔼[X] = \lambda$ and $\sigma^2 = \mathop{\mathrm{var}}\nolimits[X] = \lambda^2 \lt \infty$ (yielding $\sigma^2/n = 25/100 = 1/4$ at $\lambda = 5, n = 100$ by `Theorem 8.3`), whereas `Mathlib` and many probability texts (e.g., Bass (2024, Definition (densities and common distributions))) parameterize $\mathop{\mathrm{exponential}}\nolimits(\lambda)$ by rate $\lambda e^{-\lambda x}$ (mean $\lambda^{-1}$, variance $\lambda^{-2}$).

**Note.** Section 8.7 Applying the Central Limit Theorem. Source passage: Ch_08/Ch_08.md, lines 167-167; manuscript p. 169.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Example (8.7 gamma sample mean)

**Depends on:** Theorem 8.3, Definition (8.7 approximate normal distribution of the sample mean)

**Statement.**
**Example**: If $X \sim \mathop{\mathrm{gamma}}\nolimits(2,1)$ and $n=500$, then $\bar{X} _ {n} \underset{a}{\sim} \mathrm{\nobreakspace N}(2,1 / 250)$.

**Note (addendum).** Mathematical completion: Assume $X _ 1, \dots, X _ n$ are i.i.d. $\mathop{\mathrm{gamma}}\nolimits(2, 1)$ with density $f(x) = xe^{-x}\mathbb{1}\lbrace x \gt 0\rbrace$; by `Definition A.20`, $\mu = \int _ 0^{\infty} x^2 e^{-x}\thinspace dx = \Gamma(3) = 2$ and $𝔼[X^2] = \int _ 0^{\infty} x^3 e^{-x}\thinspace dx = \Gamma(4) = 6$, so $\sigma^2 = 6 - 2^2 = 2 \lt \infty$ and $\sigma^2/n = 2/500 = 1/250$ by `Theorem 8.3`.

**Note.** Section 8.7 Applying the Central Limit Theorem. Source passage: Ch_08/Ch_08.md, lines 169-169; manuscript p. 169.

---

### Example (8.7 U.S. wages)

**Depends on:** Theorem 8.3, Definition (8.7 approximate normal distribution of the sample mean), Example (Section 7.8 Illustrating Chebyshev's)

**Statement.**
**Example**: U.S. wages. Since $\mu=24$ and $\sigma^{2}=430, \bar{X} _ {n} \underset{a}{\sim} \mathrm{\nobreakspace N}(24,0.43)$ if $n=1000$. We can also use the calculation to revisit the question of Section 7.8: how large does $n$ need to be so that $\bar{X} _ {n}$ is within &#8203;\$1 of the true mean? The asymptotic approximation states that if $n=2862$ then $1 / \mathop{\mathrm{sd}}\nolimits\left(\bar{X} _ {n}\right)=\sqrt{2862 / 430}=2.58$. Then

$$
    ℙ\left[\left\vert\bar{X} _ {n}-\mu\right\vert \geq 1\right] \underset{a}{\sim} ℙ[\vert\mathrm{\nobreakspace N}(0,1)\vert \geq 2.58]=0.01
$$

from the normal table. Thus the asymptotic approximation indicates that a sample size of $n=2862$ is sufficient for this degree of accuracy, which is considerably different from the $n=43,000$ obtained by Chebyshev's inequality.

**Note (addendum).** Mathematical completion: Assume an i.i.d. wage sample $X _ 1, \dots, X _ n$ with $\mu = 24$ and $\sigma^2 = 430$. Solving $2(1 - \Phi(\sqrt{n/430})) = 0.01$ with the rounded two-decimal normal quantile $z _ {0.995} \approx 2.58$ gives $n = 430 \times 2.58^2 = 2862.252$ (rounded to ${2862}$, where $\sqrt{2862/430} \approx 2.5799$ and $2(1 - \Phi(\sqrt{2862/430})) \approx 0.00988$), whereas the exact quantile $\Phi^{-1}(0.995) \approx 2.57583$ gives $n = \lceil 430 \times (\Phi^{-1}(0.995))^2 \rceil = \lceil 2853.01 \rceil = 2854$. Unlike the Chebyshev sample size $n = 43{,}000$ in `Example (Section 7.8 Illustrating Chebyshev's)`, which guarantees $ℙ(\vert\bar{X} _ n - \mu\vert \ge 1) \le 0.01$ non-asymptotically for every finite $n \ge 43{,}000$, $n = 2862$ relies on the large-sample CLT limit $\lim _ {n \to \infty}ℙ(\sqrt{n}\vert\bar{X} _ n - \mu\vert/\sigma \ge z) = 2(1 - \Phi(z))$ (`Theorem 8.3`) and can differ by $O(n^{-1/2})$ from exact finite-sample tail probabilities under heavy wage skewness (Davidson (1994, Theorem 25.7); `Theorem 9.11`).

**Note.** Section 8.7 Applying the Central Limit Theorem. Source passage: Ch_08/Ch_08.md, lines 171-177; manuscript p. 169-170.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Example (8.9 reciprocal normal limit)

**Depends on:** Theorem 8.6

**Statement.**
For example, consider the function $h(u)=u^{-1}$. It is discontinuous at $u=0$. But if the limit distribution equals zero with probability zero (as is the case with the CLT), then $h(u)$ satisfies the conditions of Theorem 8.6. Thus if $Z _ {n} \xrightarrow[d]{ } Z \sim \mathrm{\nobreakspace N}(0,1)$ then $Z _ {n}^{-1} \xrightarrow[d]{ } Z^{-1}$.

**Note (addendum).** Mathematical completion: Because `Theorem 8.6` requires a total Borel-measurable map $h : ℝ \to ℝ$, formally set $h(u) = u^{-1}$ for $u \ne 0$ and $h(0) = 0$ (matching `Mathlib`'s division-by-zero convention on the finite-sample event $\lbrace Z _ n = 0\rbrace$, which satisfies $\limsup _ {n \to \infty}ℙ(Z _ n = 0) \le ℙ(Z = 0) = 0$ by the Portmanteau closed-set bound in van der Vaart (1998, Lemma 2.2)). Then $D _ h = \lbrace0\rbrace$ has $ℙ(Z \in D _ h) = 0$ for $Z \sim \mathrm{N}(0, 1)$, so $h(Z _ n) \xrightarrow{d} Z^{-1}$ by `Theorem 8.6` (note that in the CLT, $ℙ(\mathrm{N}(0, \sigma^2) = 0) = 0$ requires non-degenerate variance $\sigma^2 \gt 0$; also $Z^{-1}$ has infinite first moment $𝔼\vert Z^{-1}\vert = \infty$, illustrating that `Theorem 8.6` requires no finite moments of $h(Z){}$).

**Note.** Section 8.9 Delta Method. Source passage: Ch_08/Ch_08.md, lines 214-214; manuscript p. 171.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (Section 8.10 delta method examples)

**Depends on:** Theorem 8.3, Theorem 8.5, Theorem 8.8

**Statement.**
For univariate $X$ with finite variance, $\sqrt{n}\left(\bar{X} _ {n}-\mu\right) \xrightarrow[d]{ } \mathrm{N}\left(0, \sigma^{2}\right)$. The Delta Method implies the following results.

1. $\sqrt{n}\left(\bar{X} _ {n}^{2}-\mu^{2}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0,(2 \mu)^{2} \sigma^{2}\right)$.
2. $\sqrt{n}\left(\exp \left(\bar{X} _ {n}\right)-\exp (\mu)\right) \xrightarrow[d]{ } \mathrm{N}\left(0, \exp (2 \mu) \sigma^{2}\right)$.
3. For $X\gt0, \sqrt{n}\left(\log \left(\bar{X} _ {n}\right)-\log (\mu)\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \frac{\sigma^{2}}{\mu^{2}}\right)$.

For bivariate $X$ and $Y$ with finite variances,

$$
    \sqrt{n}\binom{\bar{X} _ {n}-\mu _ {X}}{\bar{Y} _ {n}-\mu _ {Y}} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma) .
$$

The Delta Method implies the following results.

1. $\sqrt{n}\left(\bar{X} _ {n} \bar{Y} _ {n}-\mu _ {X} \mu _ {Y}\right) \xrightarrow[d]{ } \mathrm{N}\left(0, h^{\prime} \Sigma h\right)$ where $h=\binom{\mu _ {Y}}{\mu _ {X}}$.
2. If $\mu _ {Y} \neq 0, \sqrt{n}\left(\frac{\bar{X} _ {n}}{\bar{Y} _ {n}}-\frac{\mu _ {X}}{\mu _ {Y}}\right) \xrightarrow[d]{ } \mathrm{N}\left(0, h^{\prime} \Sigma h\right)$ where $h=\binom{1 / \mu _ {Y}}{-\mu _ {X} / \mu _ {Y}^{2}}$.
3. $\sqrt{n}\left(\bar{X} _ {n}^{2}+\bar{X} _ {n} \bar{Y} _ {n}-\left(\mu _ {X}^{2}+\mu _ {X} \mu _ {Y}\right)\right) \xrightarrow[d]{ } \mathrm{N}\left(0, h^{\prime} \Sigma h\right)$ where $h=\binom{2 \mu _ {X}+\mu _ {Y}}{\mu _ {X}}$.

**Note (addendum).** Mathematical completion: Assume i.i.d. observations $X _ 1, \dots, X _ n$ in the univariate list ($𝔼[X^2] \lt \infty$) and i.i.d. pairs $(X _ 1, Y _ 1), \dots, (X _ n, Y _ n)$ in the bivariate list ($𝔼[X^2] \lt \infty$ and $𝔼[Y^2] \lt \infty$, so $𝔼\Vert(X, Y)\Vert^2 \lt \infty$ in `Theorem 8.5`). In univariate item 1 ($h _ 1(u) = u^2$, $h _ 1^{\prime}(\mu) = 2\mu$), the $\sqrt{n}$-limit degenerates to ${0}$ when $\mu = 0$ (where $n\bar{X} _ n^2 \xrightarrow{d} \sigma^2\chi _ 1^2$; `Result (8.9 scalar delta method)`); in item 2 ($h _ 2(u) = e^u$, $h _ 2^{\prime}(\mu) = e^\mu$), $e^{2\mu}\sigma^2 \gt 0$ whenever $\sigma^2 \gt 0$; in item 3 ($h _ 3(u) = \log u$, $h _ 3^{\prime}(\mu) = 1/\mu$), `Theorem 8.8` asymptotically requires only $\mu = 𝔼[X] \gt 0$ (extending $\log$ Borel-measurably to $ℝ$), whereas the printed condition $X \gt 0$ a.s. additionally guarantees ${\mu \gt 0}$ and $\bar{X} _ n \gt 0$ a.s. for every finite $n \ge 1$. In the bivariate list, note that $h$ denotes the evaluated gradient $𝑯(\mu _ X, \mu _ Y) = \nabla g(\mu _ X, \mu _ Y) \in ℝ^2$ rather than the transformation $g$ itself: for $g _ 1(u, v) = u v$, $\nabla g _ 1 = (v, u)^{\prime}$ gives $h^{\prime}\boldsymbol{\Sigma}h = \mu _ Y^2\sigma _ X^2 + 2\mu _ X\mu _ Y\sigma _ {XY} + \mu _ X^2\sigma _ Y^2$ (degenerate at $\mu _ X = \mu _ Y = 0$); for $g _ 2(u, v) = u/v$ ($\mu _ Y \ne 0$, with $ℙ(\bar{Y} _ n = 0) \to 0$; cf. `hansen_2022_econometrics :: Definition (7.10 plug-in derivative matrix)`), $\nabla g _ 2 = (v^{-1}, -uv^{-2})^{\prime}$ gives $h^{\prime}\boldsymbol{\Sigma}h = \mu _ Y^{-4}(\mu _ Y^2\sigma _ X^2 - 2\mu _ X\mu _ Y\sigma _ {XY} + \mu _ X^2\sigma _ Y^2)$; and for $g _ 3(u, v) = u^2 + u v$, $\nabla g _ 3 = (2u + v, u)^{\prime}$ (degenerate at $\mu _ X = \mu _ Y = 0$).

**Note.** In the bivariate display Σ denotes the covariance matrix of (X,Y), as in the multivariate CLT. Section 8.10 Examples. Source passage: Ch_08/Ch_08.md, lines 248-264; manuscript p. 171-172.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
