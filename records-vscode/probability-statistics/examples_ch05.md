<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch05.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 3 entries (3 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (5.3 even normal moments)

**Depends on:** Theorem 5.6, Definition A.9

**Statement.**
For a definition of the double factorial $k!!$ see Section A.3. Using Theorem 5.6 we find $\mathbb{E}\left[Z^{4}\right]=3$, $\mathbb{E}\left[Z^{6}\right]=15, \mathbb{E}\left[Z^{8}\right]=105$, and $\mathbb{E}\left[Z^{10}\right]=945$.

**Note (addendum).** Mathematical completion: Inherits $Z \sim \mathrm{N}(0, 1)$ from `Theorem 5.5` and `Theorem 5.6`; applying `Theorem 5.6` ($\mathbb{E}[Z^{2m}] = (2m - 1)!!$; `hansen_2022_econometrics :: Theorem 5.1`) and `Definition A.9` at $m = 2, 3, 4, 5$ gives $3!! = 3 \times 1 = 3$, $5!! = 5 \times 3!! = 15$, $7!! = 7 \times 5!! = 105$, and $9!! = 9 \times 7!! = 945$.

**Note.** Section 5.3 Moments of the Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 70-70; manuscript p. 114.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (5.5 normal probabilities and quantiles)

**Depends on:** Definition 5.1, Definition (5.2 standard normal distribution function), Result (5.2 standard normal symmetry)

**Statement.**
The normal distribution is commonly used for statistical inference. Its quantiles are used for hypothesis testing and confidence interval construction. Therefore having a basic acquaintance with the quantiles of the normal distribution can be useful for practical application. A few important quantiles of the normal distribution are listed in Table 5.1.

Table 5.1: Normal Probabilities and Quantiles

|  | $\mathbb{P}[Z \leq x]$ | $\mathbb{P}[Z>x]$ | $\mathbb{P}[\lvert Z\rvert>x]$ |
| :--- | :--- | :--- | :--- |
| $x=0.00$ | 0.50 | 0.50 | 1.00 |
| $x=1.00$ | 0.84 | 0.16 | 0.32 |
| $x=1.65$ | 0.950 | 0.050 | 0.100 |
| $x=1.96$ | 0.975 | 0.025 | 0.050 |
| $x=2.00$ | 0.977 | 0.023 | 0.046 |
| $x=2.33$ | 0.990 | 0.010 | 0.020 |
| $x=2.58$ | 0.995 | 0.005 | 0.010 |

**Note (addendum).** Mathematical completion: For $Z \sim \mathrm{N}(0, 1)$ and any threshold $x \ge 0$, continuity ($\mathbb{P}(Z = \pm x) = 0$) and `Result (5.2 standard normal symmetry)` ($\Phi(-x) = 1 - \Phi(x)$) relate the three columns by $\mathbb{P}(Z \le x) = \Phi(x)$, $\mathbb{P}(Z > x) = 1 - \Phi(x)$, and $\mathbb{P}(|Z| > x) = \mathbb{P}(Z > x) + \mathbb{P}(Z < -x) = 2(1 - \Phi(x))$ (note that $x \ge 0$ is required for the third formula since $\mathbb{P}(|Z| > x) = 1$ for $x < 0$). Also note that rows $x = 1.65, 1.96, 2.33, 2.58$ round the exact upper quantiles $\Phi^{-1}(0.95) \approx 1.6449$, $\Phi^{-1}(0.975) \approx 1.9600$, $\Phi^{-1}(0.99) \approx 2.3263$, and $\Phi^{-1}(0.995) \approx 2.5758$ to two decimal places while displaying the nominal target tail probabilities (for instance, at $x = 1.65$ exactly, $\Phi(1.65) \approx 0.9505$, $\mathbb{P}(Z > 1.65) \approx 0.0495$, and $\mathbb{P}(|Z| > 1.65) \approx 0.0989$).

**Note.** Table 5.1 evaluates lower-tail, upper-tail, and two-sided probabilities for seven standard normal thresholds. Section 5.5 Normal Quantiles. Source passage: Ch_05/Ch_05.md, lines 88-100; manuscript p. 114-115.

---

### Example (5.5 numerical distribution and quantile functions in software)

**Depends on:** none

**Statement.**
Traditionally, statistical and econometrics textbooks would include extensive tables of normal (and other) quantiles. This is unnecessary today since these calculations are embedded in statistical software. For convenience, we list the appropriate commands in MATLAB, R, and Stata to compute the cumulative distribution function of commonly used statistical distributions.

Numerical Cumulative Distribution Function

To calculate $\mathbb{P}[Z \leq x]$ for given $x$

|  | MATLAB | R | Stata |
| :--- | :--- | :--- | :--- |
| $\mathrm{N}(0,1)$ | `normcdf(x)` | `pnorm(x)` | `normal(x)` |
| $\chi_{r}^{2}$ | `chi2cdf(x,r)` | `pchisq(x,r)` | `chi2(r,x)` |
| $t_{r}$ | `tcdf(x,r)` | `pt(x,r)` | `1-ttail(r,x)` |
| $F_{r, k}$ | `fcdf(x,r,k)` | `pf(x,r,k)` | `F(r,k,x)` |
| $\chi_{r}^{2}(d)$ | `ncx2cdf(x,r,d)` | `pchisq(x,r,d)` | `nchi2(r,d,x)` |
| $F_{r, k}(d)$ | `ncfcdf(x,r,k,d)` | `pf(x,r,k,d)` | `1-nFtail(r,k,d,x)` |

Here we list the appropriate commands to compute the inverse probabilities (quantiles) of the same distributions.

Numerical Quantile Function

To calculate $x$ which solves $p=\mathbb{P}[Z \leq x]$ for given $p$

|  | MATLAB | R | Stata |
| :--- | :--- | :--- | :--- |
| $\mathrm{N}(0,1)$ | `norminv(p)` | `qnorm(p)` | `invnormal(p)` |
| $\chi_{r}^{2}$ | `chi2inv(p,r)` | `qchisq(p,r)` | `invchi2(r,p)` |
| $t_{r}$ | `tinv(p,r)` | `qt(p,r)` | `invttail(r,1-p)` |
| $F_{r, k}$ | `finv(p,r,k)` | `qf(p,r,k)` | `invF(r,k,p)` |
| $\chi_{r}^{2}(d)$ | `ncx2inv(p,r,d)` | `qchisq(p,r,d)` | `invnchi2(r,d,p)` |
| $F_{r, k}(d)$ | `ncfinv(p,r,k,d)` | `qf(p,r,k,d)` | `invnFtail(r,k,d,1-p)` |

**Note (addendum).** Mathematical completion: Valid parameter domains for the six distributions are degrees of freedom $r > 0$, $k > 0$ and noncentrality parameter $d \ge 0$. Because each of these six laws has a strictly positive continuous Lebesgue density on its open support ($\mathbb{R}$ for $\mathrm{N}(0, 1)$ and $t_{r}$, and $(0, \infty)$ for $\chi_{r}^{2}$, $F_{r,k}$, $\chi_{r}^{2}(d)$, and $F_{r,k}(d)$), its CDF $F$ is continuous and strictly increasing on that open support with range $(0, 1)$, so $p = \mathbb{P}(Z \le x)$ has a unique finite quantile solution $x = F^{-1}(p)$ specifically for $p \in (0, 1)$.

**Note.** The two reference tables of Section 5.5: MATLAB, R and Stata commands for the distribution function and for the quantile function of the normal, chi-square, student t, F, non-central chi-square and non-central F distributions. The companion volume prints the same tables in its Section 5.2. Section 5.5 Normal Quantiles. Source passage: Ch_05/Ch_05.md, lines 103-131; manuscript p. 115.
