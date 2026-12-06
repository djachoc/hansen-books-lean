<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch05.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 3 entries (3 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (5.2 numerical distribution and quantile functions in software)

**Depends on:** none

**Statement.**
The normal distribution and its relatives (the chi-square, student t, F, non-central chi-square, and F) are frequently used for inference to calculate critical values and p-values. This involves evaluating the normal $\operatorname{cdf} \Phi(x)$ and its inverse. Since the $\operatorname{cdf} \Phi(x)$ is not available in closed form, statistical textbooks have traditionally provided tables for this purpose. Such tables are not used currently as these calculations are embedded in modern statistical software. For convenience, we list the appropriate commands in MATLAB, R, and Stata to compute the cumulative distribution function of commonly used statistical distributions.

**Numerical Cumulative Distribution Functions**
To calculate $\mathbb{P}[Z \leq x]$ for given $x$

|  | MATLAB | R | Stata |
| :--- | :--- | :--- | :--- |
| N $(0,1)$ | `normcdf(x)` | `pnorm(x)` | `normal(x)` |
| $\chi_{r}^{2}$ | `chi2cdf(x,r)` | `pchisq(x,r)` | `chi2(r,x)` |
| $t_{r}$ | `tcdf(x,r)` | `pt(x,r)` | `1-ttail(r,x)` |
| $F_{r, k}$ | `fcdf(x,r,k)` | `pf(x,r,k)` | `F(r,k,x)` |
| $\chi_{r}^{2}(d)$ | `ncx2cdf(x,r,d)` | `pchisq(x,r,d)` | `nchi2(r,d,x)` |
| $F_{r, k}(d)$ | `ncfcdf(x,r,k,d)` | `pf(x,r,k,d)` | `1-nFtail(r,k,d,x)` |


Here we list the appropriate commands to compute the inverse probabilities (quantiles) of the same distributions.

**Numerical Quantile Functions**
To calculate $x$ which solves $p=\mathbb{P}[Z \leq x]$ for given $p$

|  | MATLAB | R | Stata |
| :--- | :--- | :--- | :--- |
| N $(0,1)$ | `norminv(p)` | `qnorm(p)` | `invnormal(p)` |
| $\chi_{r}^{2}$ | `chi2inv(p,r)` | `qchisq(p,r)` | `invchi2(r,p)` |
| $t_{r}$ | `tinv(p,r)` | `qt(p,r)` | `invttail(r,1-p)` |
| $F_{r, k}$ | `finv(p,r,k)` | `qf(p,r,k)` | `invF(r,k,p)` |
| $\chi_{r}^{2}(d)$ | `ncx2inv(p,r,d)` | `qchisq(p,r,d)` | `invnchi2(r,d,p)` |
| $F_{r, k}(d)$ | `ncfinv(p,r,k,d)` | `qf(p,r,k,d)` | `invnFtail(r,k,d,1-p)` |

**Note (addendum).** Mathematical completion: Domain and parameter conventions across MATLAB, R, and Stata: degrees of freedom require real $r > 0$ and $k > 0$, and in all three environments the noncentrality parameter $d \ge 0$ in $\chi_{r}^{2}(d)$ and $F_{r,k}(d)$ follows the sum-of-squared-means convention $d = \mu'\Sigma^{-1}\mu$ of item 6 of `Theorem 5.3` (rather than $\frac{1}{2}\mu'\Sigma^{-1}\mu$ used in part of the older literature). For the quantile functions solving $p = \mathbb{P}[Z \le x]$, strict interiority $p \in (0, 1)$ is required for a unique finite quantile $x$ (on $\mathbb{R}$ for $\mathrm{N}(0, 1)$ and $t_{r}$, and on $(0, \infty)$ for $\chi_{r}^{2}$, $F_{r,k}$, $\chi_{r}^{2}(d)$, and $F_{r,k}(d)$); note also in IEEE-754 floating-point arithmetic that for extreme upper-tail probabilities $p \approx 1$ (or large $x$), Stata's `1-ttail(r,x)` and `invttail(r,1-p)` can lose precision from subtracting near $1$, where R's `pt(x, r, lower.tail = FALSE)` / `qt(alpha, r, lower.tail = FALSE)` or working directly with upper-tail probabilities avoids catastrophic cancellation.

**Note.** The two reference tables of Section 5.2: MATLAB, R and Stata commands for the distribution function and for the quantile function of the normal, chi-square, student t, F, non-central chi-square and non-central F distributions. Section 5.2 The Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 52-79; manuscript p. 140.

---

### Example (5.10 uninformative confidence interval)

**Depends on:** Definition (5.10 confidence interval and coverage probability)

**Statement.**
There is not a unique method to construct confidence intervals. For example, one simple (yet silly) interval is

$$
\widehat{C}=\left\{\begin{array}{cc}
\mathbb{R} & \text { with probability } 1-\alpha \\
\{\widehat{\beta}\} & \text { with probability } \alpha .
\end{array}\right.
$$

If $\widehat{\beta}$ has a continuous distribution, then by construction $\mathbb{P}[\beta \in \widehat{C}]=1-\alpha$, so this confidence interval has perfect coverage. However, $\widehat{C}$ is uninformative about $\widehat{\beta}$ and is therefore not useful.

**Note (printed slip).** The last sentence prints “$\widehat{C}$ is uninformative about $\widehat{\beta}$”. Read “uninformative about $\beta$”, the coefficient the interval is meant to cover.

**Note (addendum).** Mathematical completion: Formalizing (5.10)'s randomized construction on a probability space $(\Omega, \mathcal{F}, \mathbb{P})$ introduces an auxiliary randomization variable $W \sim \mathrm{Bernoulli}(1 - \alpha)$ ($\alpha \in [0, 1]$) with $\widehat{C} = \mathbb{R}$ on $\{W = 1\}$ and $\widehat{C} = \{\widehat{\beta}\}$ on $\{W = 0\}$. Partitioning over $\{W = 1\}$ and $\{W = 0\}$ gives $\mathbb{P}[\beta \in \widehat{C}] = \mathbb{P}[W = 1] + \mathbb{P}[W = 0,\, \widehat{\beta} = \beta]$; when $\widehat{\beta}$ has a continuous (atomless) distribution so $\mathbb{P}[\widehat{\beta} = \beta] = 0$, $0 \le \mathbb{P}[W = 0,\, \widehat{\beta} = \beta] \le \mathbb{P}[\widehat{\beta} = \beta] = 0$ yields $\mathbb{P}[\beta \in \widehat{C}] = 1 - \alpha$ identically (even without requiring $W \perp \widehat{\beta}$, whereas if $\mathbb{P}[\widehat{\beta} = \beta] > 0$ and $W \perp \widehat{\beta}$, coverage is $(1 - \alpha) + \alpha\mathbb{P}[\widehat{\beta} = \beta] > 1 - \alpha$), while its expected Lebesgue length is $(1 - \alpha)\cdot(+\infty) + \alpha\cdot 0 = +\infty$ for every $\alpha \in [0, 1)$.

**Note.** Section 5.10 Confidence Intervals for Regression Coefficients. Source passage: Ch_05/Ch_05.md, lines 437-446; manuscript p. 148.

---

### Example (5.12 interpreting and computing p-values)

**Depends on:** Definition (5.12 p-value), Definition (5.12 two-sided t test), Theorem 5.8

**Statement.**
Thus a p-value of 0.07 might be interpreted as "nearly significant", 0.05 as "borderline significant", and 0.001 as "highly significant".
In the context of the normal regression model the p-value of a t-statistic $|T|$ is $p=2\left(1-F_{n-k}(|T|)\right)$ where $F_{n-k}$ is the $t_{n-k}$ CDF. For example, in MATLAB the calculation is `2*(1-tcdf(abs(t),n-k))`. In Stata, the default is that for any estimated regression, t-statistics for each estimated coefficient are reported along with their p-values calculated using this same formula. These t-statistics test the hypotheses that each coefficient is zero.

**Note (addendum).** Mathematical completion: To verify that $p = 2(1 - F_{n-k}(|T|))$ instantiates `Definition (5.12 p-value)` ($p = 1 - G(S)$ for rejection rule $S > c$), set $S = |T| \ge 0$; under $\mathbb{H}_{0}$ (`Theorem 5.8`, assuming $n > k \ge 1$, $\sigma^{2} > 0$, and $\mathbb{P}(\operatorname{rank}(\boldsymbol{X}) = k) = 1$), $T \sim t_{n-k}$ has continuous symmetric CDF $F_{n-k}(-u) = 1 - F_{n-k}(u)$, so for every $u \ge 0$ the null CDF of $S = |T|$ is $G(u) = \mathbb{P}_{\mathbb{H}_{0}}(-u \le T \le u) = F_{n-k}(u) - F_{n-k}(-u) = 2F_{n-k}(u) - 1$, whence $p = 1 - G(|T|) = 2(1 - F_{n-k}(|T|)) = 2F_{n-k}(-|T|) \sim \mathrm{Uniform}(0, 1)$ under $\mathbb{H}_{0}$.

**Note.** Section 5.12 t Test. Source passage: Ch_05/Ch_05.md, lines 580-581; manuscript p. 151.
