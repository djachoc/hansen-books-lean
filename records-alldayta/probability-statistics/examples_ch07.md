# Probability and Statistics: Law of Large Numbers, examples

Records of *Probability and Statistics for Economists* by Bruce E. Hansen (Princeton University Press, 2022). They follow the manuscript that the author made public, dated 7 September 2021: theorem, equation, exercise and page numbers are the manuscript's and can differ from the printed book.

### Example (7.2 limit of a sequence)

**Depends on:** Definition 7.1

**Statement.**
To illustrate, Figure 7.1 displays a sequence $a_{n}$ against $n$. Also plotted are the limit $a$ and two bands of width $\delta$ about $a$. The point $n_{\delta}$ at which the sequence satisfies $\left\vert a_{n}-a\right\vert \leq \delta$ is marked.

*[Figure 7.1: image not reproduced; see manuscript p. 150.]*

Figure 7.1: Limit of a Sequence

**Note.** Section 7.2 Asymptotic Limits. Source passage: Ch_07/Ch_07.md, lines 25-25, 31-33; manuscript p. 149-150.

---

### Example (7.2 Example 1)

**Depends on:** Definition 7.1

**Statement.**
**Example 1**: $a_{n}=n^{-1}$. Pick $\delta>0$. If $n \geq 1 / \delta$ then $\left\vert a_{n}\right\vert=n^{-1} \leq \delta$. This means that the definition of convergence is satisfied with $a=0$ and $n_{\delta}=1 / \delta$. Hence $a_{n}$ converges to $a=0$.

**Note.** Section 7.2 Asymptotic Limits. Source passage: Ch_07/Ch_07.md, lines 27-27; manuscript p. 149.

---

### Example (7.2 Example 2)

**Depends on:** Definition 7.1

**Statement.**
**Example 2**: $a_{n}=n^{-1}(-1)^{n}$. Again, if $n \geq 1 / \delta$ then $\left\vert a_{n}\right\vert=n^{-1} \leq \delta$. Hence $a_{n} \rightarrow 0$.

**Note.** Section 7.2 Asymptotic Limits. Source passage: Ch_07/Ch_07.md, lines 29-29; manuscript p. 149.

---

### Example (7.2 Example 3)

**Depends on:** Definition 7.1

**Statement.**
**Example 3**: $a_{n}=\sin (\pi n / 8) / n$. Since the sine function is bounded below 1, $\left\vert a_{n}\right\vert \leq n^{-1}$. Thus if $n \geq 1 / \delta$ then $\left\vert a_{n}\right\vert=n^{-1} \leq \delta$. We conclude that $a_{n}$ converges to zero.

**Note (printed slip).** The example prints “then &#124;a_n&#124; = n^{-1} ≤ δ”. For a_n = sin(πn/8)/n the relation is &#124;a_n&#124; ≤ n^{-1} ≤ δ, as in the bound stated just before it.

**Note.** Section 7.2 Asymptotic Limits. Source passage: Ch_07/Ch_07.md, lines 35-35; manuscript p. 150.

---

### Example (7.3 Example 1)

**Depends on:** none

**Statement.**
**Example 1**: $Z_{n}$ has a two-point distribution with $\mathbb{P}\left[Z_{n}=0\right]=1-p_{n}$ and $\mathbb{P}\left[Z_{n}=a_{n}\right]=p_{n}$. It seems sensible to describe $Z_{n}$ as converging to 0 if either $p_{n} \rightarrow 0$ or $a_{n} \rightarrow 0$.

**Note.** Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 47-47; manuscript p. 150.

---

### Example (7.3 Example 2)

**Depends on:** none

**Statement.**
**Example 2**: $Z_{n}=b_{n} Z$ where $Z$ is a random variable. It seems sensible to describe $Z_{n}$ as converging to 0 if $b_{n} \rightarrow 0$.

**Note.** Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 49-49; manuscript p. 150.

---

### Example (7.3 Example 3)

**Depends on:** none

**Statement.**
**Example 3**: $Z_{n}$ has variance $\sigma_{n}^{2}$. It seems sensible to describe $Z_{n}$ as converging to 0 if $\sigma_{n}^{2} \rightarrow 0$.

**Note (addendum).** Mathematical completion: Having $\sigma_{n}^{2} = \operatorname{var}[Z_{n}] \to 0$ implies $Z_{n} \xrightarrow{p} 0$ only under the omitted centering condition $\mathbb{E}[Z_{n}] = 0$ (or more generally $\mathbb{E}[Z_{n}] \to 0$); without this condition, the constant sequence $Z_{n} = 1$ has $\sigma_{n}^{2} = 0 \to 0$ while $Z_{n} \xrightarrow{p} 1 \ne 0$, and $Z_{n} = (-1)^{n}$ has $\sigma_{n}^{2} = 0 \to 0$ without converging in probability at all (compare `Theorem 7.2`, which centers $Z_{n}$ by $\mathbb{E}[Z_{n}]$).

**Note.** Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 51-51; manuscript p. 151.

---

### Example (7.3 Example 1 continued)

**Depends on:** Example (7.3 Example 1), Definition 7.2

**Statement.**
**Example 1**: Take any $\delta>0$. If $a_{n} \rightarrow 0$ then for $n$ large enough, $a_{n}<\delta$. Then $\mathbb{P}\left[\left\vert Z_{n}\right\vert \leq \delta\right]=1$ so (7.1) holds. If $p_{n} \rightarrow 0$ then regardless of the sequence $a_{n}, \mathbb{P}\left[\left\vert Z_{n}\right\vert \leq \delta\right] \geq 1-p_{n} \rightarrow 1$. Hence we see that either $a_{n} \rightarrow 0$ or $p_{n} \rightarrow 0$ is sufficient for (7.1) as we had intuitively expected.

**Referenced equations:**

$$
    \lim _{n \rightarrow \infty} \mathbb{P}\left[\left\vert Z_{n}-c\right\vert \leq \delta\right]=1. \tag{7.1}
$$

**Note (addendum).** Mathematical completion: Well-posedness of the two-point law requires $p_{n} \in [0, 1]$ and $a_{n} \in \mathbb{R}$ for all $n \ge 1$. In the case $a_{n} \to 0$, one needs $\vert a_{n}\vert \le \delta$ (rather than the printed $a_{n} < \delta$, which holds for $a_{n} = -2\delta$ while $\vert Z_{n}\vert = 2\delta > \delta$) for $n$ sufficiently large, so that $\{Z_{n} \in \{0, a_{n}\}\} \subseteq \{\vert Z_{n}\vert \le \delta\}$ gives $\mathbb{P}[\vert Z_{n}\vert \le \delta] = 1$. In the case $p_{n} \to 0$, event inclusion $\{Z_{n} = 0\} \subseteq \{\vert Z_{n}\vert \le \delta\}$ gives $1 - p_{n} \le \mathbb{P}[Z_{n} = 0] \le \mathbb{P}[\vert Z_{n}\vert \le \delta] \le 1$ (including when $a_{n} = 0$, where $\mathbb{P}[Z_{n} = 0] = 1$), so $\mathbb{P}[\vert Z_{n}\vert \le \delta] \to 1$ by the squeeze theorem. More generally, $Z_{n} \xrightarrow{p} 0$ holds for this family if and only if $\min(\vert a_{n}\vert, p_{n}) \to 0$ as $n \to \infty$.

**Note.** Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 77-77; manuscript p. 151.

---

### Example (7.3 Example 2 continued)

**Depends on:** Example (7.3 Example 2), Definition 7.2

**Statement.**
**Example 2**: Take any $\delta>0$ and any $\epsilon>0$. Since $Z$ is a random variable it has a distribution function $F(x)$. A distribution function has the property that there is a number $B$ sufficiently large so that $F(B) \geq 1-\epsilon$ and $F(-B) \leq \epsilon$. If $b_{n} \rightarrow 0$ then there is an $n$ large enough so that $\delta / b_{n} \geq B$. Then

$$
    \begin{aligned}
    \mathbb{P}\left[\left\vert Z_{n}\right\vert \leq \delta\right] & =\mathbb{P}\left[\vert Z\vert \leq \delta / b_{n}\right] \cr
    & =F\left(\delta / b_{n}\right)-F\left(-\delta / b_{n}\right) \cr
    & \geq F(B)-F(-B) \cr
    & \geq 1-2 \epsilon .
    \end{aligned}
$$

Since $\epsilon$ is arbitrary this means $\mathbb{P}\left[\left\vert Z_{n}\right\vert \leq \delta\right] \rightarrow 1$ so (7.1) holds.

**Referenced equations:**

$$
    \lim _{n \rightarrow \infty} \mathbb{P}\left[\left\vert Z_{n}-c\right\vert \leq \delta\right]=1. \tag{7.1}
$$

**Note (addendum).** Mathematical completion: Three adjustments make the CDF derivation valid for arbitrary sequences $b_{n} \to 0$ and arbitrary distributions $F(x) = \mathbb{P}[Z \le x]$: (1) $b_{n}$ may be negative or zero, so $\delta / b_{n}$ must be replaced by $M_{n} = \delta / \vert b_{n}\vert$ when $b_{n} \ne 0$, while for $b_{n} = 0$ we have $Z_{n} = 0$ and $\mathbb{P}[\vert Z_{n}\vert \le \delta] = 1$ directly; (2) for a general right-continuous CDF $F$ that may have a point mass at $-M_{n}$, $\mathbb{P}[\vert Z\vert \le M_{n}] = F(M_{n}) - \lim_{u \uparrow -M_{n}} F(u) = F(M_{n}) - F(-M_{n}) + \mathbb{P}[Z = -M_{n}]$, so the second line is an inequality $\mathbb{P}[\vert Z\vert \le M_{n}] \ge \mathbb{P}[-M_{n} < Z \le M_{n}] = F(M_{n}) - F(-M_{n})$ rather than an equality whenever $\mathbb{P}[Z = -M_{n}] > 0$; and (3) given $\epsilon > 0$, using $\lim_{x \to +\infty} F(x) = 1$ and $\lim_{x \to -\infty} F(x) = 0$ (Bass (2024, Proposition 21.1)) to choose $B > 0$ with $F(B) \ge 1 - \epsilon$ and $F(-B) \le \epsilon$, and choosing $N$ so that $\vert b_{n}\vert \le \delta / B$ for all $n \ge N$, monotonicity of $F$ yields $1 \ge \mathbb{P}[\vert Z_{n}\vert \le \delta] \ge 1 - 2\epsilon$ for all $n \ge N$, proving $\lim_{n \to \infty} \mathbb{P}[\vert Z_{n}\vert \le \delta] = 1$ (a special case of Slutsky's product rule $b_{n}Z = o_{p}(1)O_{p}(1) = o_{p}(1)$; Bass (2024, Proposition 21.32); `hansen_2022_econometrics :: Result (6.7 stochastic order arithmetic)`).

**Note.** Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 79-90; manuscript p. 151-152.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (7.4 distribution tail probabilities)

**Depends on:** none

**Statement.**
Take any random variable $X$ with finite mean $\mu$ and finite variance. We want to bound the probability $\mathbb{P}[\vert X-\mu\vert>\delta]$ for all distributions and all $\delta$.
We can calculate the probability for known distributions. If $X$ is standard normal, then $\mathbb{P}[\vert X\vert>\delta]=2(1-\Phi(\delta))$. If logistic, then $\mathbb{P}[\vert X\vert>\delta]=2(1+\exp (\delta))^{-1}$. If Pareto, then $\mathbb{P}[\vert X\vert>\delta]=\delta^{-\alpha}$. The last example has the slowest rate of convergence as $\delta$ increases because it is a power law rather than exponential. The rate is slowest for small $\alpha$. The restriction to distributions with a finite variance requires the Pareto parameter to satisfy $\alpha>2$. We deduce that the slowest rate of convergence is attained at the bound. This means that among the examples considered the worst case for the probability bound is $\mathbb{P}[\vert X\vert>\delta] \simeq \delta^{-2}$.

**Note (addendum).** Mathematical completion: For $X \sim \mathrm{N}(0, 1)$ and standard logistic $X$ (`Definition (3.15 logistic distribution)`, both having $\mu = 0$), the two-sided formulas $\mathbb{P}[\vert X\vert > \delta] = 2(1 - \Phi(\delta)) \le 2\exp(-\delta^{2} / 2)$ (`hansen_2022_econometrics :: Result (Gaussian Tail Inequality (Chernoff Bound) B.39)`) and $\mathbb{P}[\vert X\vert > \delta] = 2(1 + \exp(\delta))^{-1}$ hold for ${\delta \ge 0}$. Under `Definition (3.21 Pareto distribution)` and `Result (3.21 Pareto moments)`, $X \sim \operatorname{Pareto}(\alpha, \beta)$ with $\beta = 1$ and $\alpha > 2$ has support $[1, \infty)$ and nonzero mean $\mu = \alpha / (\alpha - 1) \in (1, 2)$, so $\mathbb{P}[\vert X\vert > \delta] = \delta^{-\alpha}$ gives the uncentered tail for ${\delta \ge 1}$, whereas the centered tail for $\delta \ge 1 / (\alpha - 1)$ is $\mathbb{P}[\vert X - \mu\vert > \delta] = (\mu + \delta)^{-\alpha} \sim \delta^{-\alpha}$ as $\delta \to \infty$ (a symmetrized Pareto $X = S Y$ with independent $\mathbb{P}[S = \pm 1] = 1/2$ and $Y \sim \operatorname{Pareto}(\alpha, 1)$ has $\mu = 0$, $\operatorname{var}[X] = \alpha / (\alpha - 2) < \infty$ for $\alpha > 2$, and exact $\mathbb{P}[\vert X - \mu\vert > \delta] = \delta^{-\alpha}$ for ${\delta \ge 1}$). Finally, $\alpha = 2$ has $\operatorname{var}[X] = \infty$, so $\delta^{-2}$ is the infimum of tail exponents over $\{\alpha > 2\}$ rather than attained within the finite-variance Pareto family; across all distributions with variance $\sigma^{2} \in (0, \delta^{2}]$, however, Chebyshev's bound $\mathbb{P}[\vert X - \mu\vert \ge \delta] \le \sigma^{2} / \delta^{2}$ is attained with equality at any fixed $\delta > 0$ by the three-point law $\mathbb{P}[X - \mu = \pm\delta] = \sigma^{2} / (2\delta^{2})$ and $\mathbb{P}[X - \mu = 0] = 1 - \sigma^{2} / \delta^{2}$.

**Note.** Chapter 3 gives the distribution functions used here, including the standard normal distribution function Φ and the Pareto shape parameter α. Section 7.4 Chebyshev's Inequality. Source passage: Ch_07/Ch_07.md, lines 96-97; manuscript p. 152.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (7.4 Example 3 continued)

**Depends on:** Example (7.3 Example 3), Definition 7.2, Theorem 7.1

**Statement.**
Now return to Example 3 from Section 7.3. By Chebyshev's inequality and the assumption $\sigma_{n}^{2} \rightarrow 0$

$$
    \mathbb{P}\left[\left\vert Z_{n}-\mathbb{E}\left[Z_{n}\right]\right\vert>\delta\right] \leq \frac{\sigma_{n}^{2}}{\delta^{2}} \rightarrow 0 .
$$

This is the same as (7.1). Hence $\sigma_{n}^{2} \rightarrow 0$ is sufficient for (7.1).

**Referenced equations:**

$$
    \lim _{n \rightarrow \infty} \mathbb{P}\left[\left\vert Z_{n}-c\right\vert \leq \delta\right]=1. \tag{7.1}
$$

**Note (addendum).** Mathematical completion: Assuming $\mathbb{E}[Z_{n}^{2}] < \infty$ (at least for all sufficiently large $n$) and $\delta > 0$, event inclusion $\{\vert Z_{n} - \mathbb{E}[Z_{n}]\vert > \delta\} \subseteq \{\vert Z_{n} - \mathbb{E}[Z_{n}]\vert \ge \delta\}$ and `Theorem 7.1` yield $0 \le \mathbb{P}[\vert Z_{n} - \mathbb{E}[Z_{n}]\vert > \delta] \le \sigma_{n}^{2} / \delta^{2} \to 0$. Note that in (7.1) the target $c$ must not depend on $n$, so this establishes (7.1) for the centered sequence $Z_{n} - \mathbb{E}[Z_{n}]$ with $c = 0$ (i.e., $Z_{n} - \mathbb{E}[Z_{n}] \xrightarrow{p} 0$, as stated in `Theorem 7.2`); for the uncentered sequence $Z_{n}$ to satisfy $Z_{n} \xrightarrow{p} c$, one additionally needs $\mathbb{E}[Z_{n}] \to c$ (in particular $\mathbb{E}[Z_{n}] \to 0$ for $c = 0$ in `Example (7.3 Example 3)`).

**Note.** Section 7.4 Chebyshev's Inequality. Source passage: Ch_07/Ch_07.md, lines 120-126; manuscript p. 152.

---

### Example (7.6 Example 1)

**Depends on:** Theorem 7.4

**Statement.**
**Example 1:** Assume the observations have the structure $X_{i}=Z+U_{i}$ where $Z$ is a common component and $U_{i}$ is an individual-specific component. Suppose that $Z$ and $U_{i}$ are independent, and that $U_{i}$ are i.i.d. with $\mathbb{E}[U]=0$. Then

$$
    \bar{X}_{n}=Z+\bar{U}_{n} \xrightarrow[p]{ } Z .
$$

The sample mean converges in probability but not to the population mean. Instead it converges to the common component $Z$. This holds regardless of the relative variances of $Z$ and $U$.

This example shows the importance of the assumption of independence across the observations. Violations of independence can lead to a violation of the WLLN.

**Note (addendum).** Mathematical completion: Assume $Z$ and $(U_{i})_{i \ge 1}$ are defined on a common probability space $(\Omega, \mathscr{F}, \mathbb{P})$ with $\mathbb{E}\vert U_{1}\vert < \infty$, $\mathbb{E}[U_{1}] = 0$, and $\mathbb{E}\vert Z\vert < \infty$ (so $\mathbb{E}[X_{i}] = \mathbb{E}[Z]$ exists; finite variances are not required), and assume $Z$ is non-degenerate ($\mathbb{P}[Z = \mathbb{E}[Z]] < 1$, since if $Z = \mu$ a.s. then $\bar{X}_{n} \xrightarrow{p} \mu$ still satisfies the WLLN). Structurally, $(X_{i})_{i \ge 1}$ is an exchangeable sequence that is conditionally i.i.d. given $\sigma(Z)$ (de Finetti's theorem, Kallenberg (2005, Theorem 1.1)), making $(X_{i})$ strictly stationary but non-ergodic (`hansen_2022_econometrics :: Definition (14.7 time-shift invariant and trivial events)`). Here $\bar{X}_{n} \xrightarrow{p} Z$ denotes convergence in probability to the random limit $Z$: because $\vert\bar{X}_{n} - Z\vert = \vert\bar{U}_{n}\vert$ identically on $\Omega$, `Theorem 7.4` applied to $(U_{i})_{i \ge 1}$ gives $\mathbb{P}[\vert\bar{X}_{n} - Z\vert > \delta] = \mathbb{P}[\vert\bar{U}_{n}\vert > \delta] \to 0$ for every $\delta > 0$ (and $\bar{X}_{n} \xrightarrow{a.s.} Z$ by `Theorem 7.12`). When $\mathbb{P}[Z = c] < 1$ for every $c \in \mathbb{R}$, picking $\delta > 0$ with $\eta = \mathbb{P}[\vert Z - c\vert > 2\delta] > 0$ yields $\mathbb{P}[\vert\bar{X}_{n} - c\vert > \delta] \ge \mathbb{P}[\vert Z - c\vert > 2\delta] - \mathbb{P}[\vert\bar{U}_{n}\vert > \delta] \to \eta > 0$, proving $\bar{X}_{n}$ cannot converge in probability to $\mathbb{E}[X]$ (or to any constant).

**Note.** Section 7.6 Counter-Examples. Source passage: Ch_07/Ch_07.md, lines 167-175; manuscript p. 153.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kallenberg, Olav (2005): *Probabilistic Symmetries and Invariance Principles*, Springer. · [DOI 10.1007/0-387-28861-9](https://doi.org/10.1007/0-387-28861-9) · [ISBN 978-0-387-25115-8](https://openlibrary.org/isbn/9780387251158)

---

### Example (7.6 Example 2)

**Depends on:** none

**Statement.**
**Example 2:** Assume the observations are independent but have different variances. Suppose that $\operatorname{var}\left[X_{i}\right]=$ 1 for $i \leq n / 2$ and $\operatorname{var}\left[X_{i}\right]=n$ for $i>n / 2$. (Thus half of the observations have a much larger variance than the other half.) Then $\operatorname{var}\left[\bar{X}_{n}\right]=\left(n / 2+n^{2} / 2\right) / n^{2} \rightarrow 1 / 2$ does not converge to zero. $\bar{X}_{n}$ does not converge in probability.

This example shows the importance of the "identical distribution" assumption. With sufficient heterogeneity the WLLN can fail.

**Note (addendum).** The example concludes that the sample mean “does not converge in probability” from the fact that its variance tends to 1/2. A variance that does not vanish shows that the variance criterion (Theorem 7.2) cannot be applied; by itself it does not rule out convergence in probability.

**Note (addendum).** Mathematical completion: Because the cutoff $i \le n / 2$ depends on $n$, the specification defines a triangular array $(X_{n,i})_{1 \le i \le n}$ of row-wise independent random variables with $\operatorname{var}[X_{n,i}] = 1$ for $1 \le i \le \lfloor n / 2 \rfloor$ and $\operatorname{var}[X_{n,i}] = n$ for $\lfloor n / 2 \rfloor < i \le n$, giving $\operatorname{var}[\bar{X}_{n}] = (\lfloor n / 2 \rfloor + n\lceil n / 2 \rceil) / n^{2} \to 1 / 2$ for both even and odd $n$ (violating the uncorrelated $L^{2}$-WLLN variance condition $n^{-2}\sum_{i=1}^{n} \operatorname{var}[X_{n,i}] \to 0$ of Davidson (1994, Theorem 19.1)). To exhibit genuine non-convergence under this variance schedule, take independent $X_{n,i} \sim \mathrm{N}(0, 1)$ for $i \le \lfloor n / 2 \rfloor$ and $X_{n,i} \sim \mathrm{N}(0, n)$ for $i > \lfloor n / 2 \rfloor$: then $\bar{X}_{n} \sim \mathrm{N}(0, v_{n})$ with $v_{n} \to 1 / 2$, so $\limsup_{n \to \infty} \mathbb{P}[\vert\bar{X}_{n} - c\vert \le \delta] \le \mathbb{P}[\vert\mathrm{N}(0, 1/2)\vert \le \delta] < 1$ for every $c \in \mathbb{R}$ and $\delta > 0$ (likewise for the single sequence $X_{i} \sim \mathrm{N}(0, 2i)$ independently, where $\operatorname{var}[\bar{X}_{n}] = 1 + 1/n \to 1$). Conversely, to confirm that $\operatorname{var}[\bar{X}_{n}] \to 1 / 2$ alone does not preclude convergence in probability, keep $\mathbb{P}[X_{n,i} = \pm 1] = 1/2$ for $i \le \lfloor n / 2 \rfloor$ and set $\mathbb{P}[X_{n,i} = \pm n^{3/2}] = 1 / (2n^{2})$, $\mathbb{P}[X_{n,i} = 0] = 1 - 1 / n^{2}$ for $i > \lfloor n / 2 \rfloor$: then $\mathbb{E}[X_{n,i}] = 0$ and $\operatorname{var}[X_{n,i}] = n$, yet $\mathbb{P}[\exists i > \lfloor n / 2 \rfloor : X_{n,i} \ne 0] \le \lceil n / 2 \rceil / n^{2} \to 0$, so $\bar{X}_{n} \xrightarrow{p} 0$ despite $\operatorname{var}[\bar{X}_{n}] \to 1 / 2$.

**Note.** Section 7.6 Counter-Examples. Source passage: Ch_07/Ch_07.md, lines 177-179; manuscript p. 153.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Example (7.6 Example 3)

**Depends on:** none

**Statement.**
**Example 3:** Assume the observations are i.i.d. Cauchy with density $f(x)=1 /\left(\pi\left(1+x^{2}\right)\right)$. The assumption $\mathbb{E}\vert X\vert<\infty$ fails. The characteristic function of the Cauchy distribution ${ }^{1}$ is $C(t)=\exp (-\vert t\vert)$. This result means that the characteristic function of $\bar{X}_{n}$ is

$$
    \mathbb{E}\left[\exp \left(i t \bar{X}_{n}\right)\right]=\prod_{i=1}^{n} \mathbb{E}\left[\exp \left(\frac{i t X_{i}}{n}\right)\right]=C\left(\frac{t}{n}\right)^{n}=\exp \left(-\left\vert\frac{t}{n}\right\vert\right)^{n}=\exp (-\vert t\vert)=C(t) .
$$

This is the characteristic function of $X$. Hence $\bar{X}_{n} \sim$ Cauchy has the same distribution as $X$. Thus $\bar{X}_{n}$ does not converge in probability.

This example shows the importance of the finite mean assumption. If $\mathbb{E}\vert X\vert<\infty$ fails the sample mean will not converge in probability to a finite value.

${ }^{1}$ Finding the characteristic function of the Cauchy distribution is an exercise in advanced calculus so is not presented here.

**Note (addendum).** The closing sentence says that if E&#124;X&#124; < ∞ fails the sample mean will not converge in probability to a finite value. The Cauchy calculation shows this for the Cauchy case; a finite absolute mean is sufficient for the WLLN (Theorem 7.4), and its failure alone does not imply non-convergence.

**Note (addendum).** Mathematical completion: Four analytical steps substantiate the Cauchy example (Davidson (1994, Example 18.18)) and clarify the $\mathbb{E}\vert X\vert = \infty$ boundary: (1) $\mathbb{E}\vert X\vert = \frac{2}{\pi}\lim_{M \to \infty} \int_{0}^{M} \frac{x}{1 + x^{2}}\,dx = \frac{1}{\pi}\lim_{M \to \infty} \ln(1 + M^{2}) = \infty$; (2) to derive $C(t) = e^{-\vert t\vert}$ without contour integration, note $\int_{-\infty}^{\infty} e^{ixu}\frac{1}{2}e^{-\vert u\vert}\,du = \frac{1}{2}(\frac{1}{1 - ix} + \frac{1}{1 + ix}) = \frac{1}{1 + x^{2}}$, so for any $\epsilon > 0$, Fubini's Theorem (`Theorem A.23`) gives $\frac{1}{\pi}\int_{-\infty}^{\infty} \frac{e^{itx - \epsilon\vert x\vert}}{1 + x^{2}}\,dx = \int_{-\infty}^{\infty} e^{-\vert u\vert}\frac{\epsilon}{\pi(\epsilon^{2} + (t + u)^{2})}\,du \to e^{-\vert t\vert}$ as ${\epsilon \downarrow 0}$ by `Theorem A.26`; (3) uniqueness of characteristic functions (van der Vaart (1998, Lemma 2.15)) implies $\bar{X}_{n} \sim \operatorname{Cauchy}$, whence for every $c \in \mathbb{R}$, $\mathbb{P}[\vert\bar{X}_{n} - c\vert \le 1] = \frac{1}{\pi}(\arctan(c + 1) - \arctan(c - 1)) \le \frac{1}{2} < 1$, ruling out $\bar{X}_{n} \xrightarrow{p} c$; and (4) $\mathbb{E}\vert X_{1}\vert = \infty$ does not by itself rule out $\bar{X}_{n} \xrightarrow{p} \mu \in \mathbb{R}$ (by van der Vaart (1998, Proposition 2.16), i.i.d. $\bar{X}_{n} \xrightarrow{p} \mu$ holds iff the characteristic function is differentiable at ${0}$ with $\varphi_{X}^{\prime}(0) = i\mu$, whereas $\mathbb{E}\vert X_{1}\vert = \infty$ always rules out $\bar{X}_{n} \xrightarrow{a.s.} \mu$ by Kolmogorov's converse in `Theorem 7.12`): let $(X_{i})_{i \ge 1}$ be i.i.d. symmetric with $\mathbb{P}[X_{1} > x] = \mathbb{P}[X_{1} < -x] = (2x\ln x)^{-1}$ for $x \ge e$, $\mathbb{P}[0 < \vert X_{1}\vert \le e] = 0$, and $\mathbb{P}[X_{1} = 0] = 1 - e^{-1}$. Then $\mathbb{E}\vert X_{1}\vert \ge \int_{e}^{\infty} (x\ln x)^{-1}\,dx = \infty$, yet on $(e, \infty)$ $\vert X_{1}\vert$ has density $\frac{\ln x + 1}{x^{2}(\ln x)^{2}} \le \frac{2}{x^{2}\ln x}$, so for $n \ge 8 > e^{2}$ truncating $\widetilde{X}_{n,i} = X_{i}\mathbb{1}\{\vert X_{i}\vert \le n\}$ gives $\mathbb{P}[\bar{X}_{n} \ne \bar{\widetilde{X}}_{n}] \le n\mathbb{P}[\vert X_{1}\vert > n] = (\ln n)^{-1} \to 0$ and $\operatorname{var}[\bar{\widetilde{X}}_{n}] \le n^{-1}(\int_{e}^{\sqrt{n}} \frac{2}{\ln x}\,dx + \int_{\sqrt{n}}^{n} \frac{2}{\ln x}\,dx) \le 2n^{-1/2} + 4(\ln n)^{-1} \to 0$, yielding $\bar{X}_{n} \xrightarrow{p} 0$.

**Note.** Section 7.6 Counter-Examples. Source passage: Ch_07/Ch_07.md, lines 181-189, 730-730; manuscript p. 154.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (Section 7.7 sample moments)

**Depends on:** Theorem 7.4

**Statement.**
The WLLN can be used to establish the convergence in probability of many sample moments.

1. If $\mathbb{E}\vert X\vert<\infty, \frac{1}{n} \sum_{i=1}^{n} X_{i} \xrightarrow[p]{ } \mathbb{E}[X]$
2. If $\mathbb{E}\left[X^{2}\right]<\infty, \frac{1}{n} \sum_{i=1}^{n} X_{i}^{2} \xrightarrow[p]{ } \mathbb{E}\left[X^{2}\right]$
3. If $\mathbb{E}\vert X\vert^{m}<\infty, \frac{1}{n} \sum_{i=1}^{n}\left\vert X_{i}\right\vert^{m} \xrightarrow[p]{ } \mathbb{E}\vert X\vert^{m}$
4. If $\mathbb{E}[\exp (X)]<\infty, \frac{1}{n} \sum_{i=1}^{n} \exp \left(X_{i}\right) \xrightarrow[p]{ } \mathbb{E}[\exp (X)]$
5. If $\mathbb{E}\vert\log (X)\vert<\infty, \frac{1}{n} \sum_{i=1}^{n} \log \left(X_{i}\right) \xrightarrow[p]{ } \mathbb{E}[\log (X)]$
6. For $X_{i} \geq 0, \frac{1}{n} \sum_{i=1}^{n} \frac{1}{1+X_{i}} \xrightarrow[p]{ } \mathbb{E}\left[\frac{1}{1+X}\right]$
7. $\frac{1}{n} \sum_{i=1}^{n} \sin \left(X_{i}\right) \xrightarrow[p]{ } \mathbb{E}[\sin (X)]$.

**Note (addendum).** Mathematical completion: Throughout items 1–7, assume $(X_{i})_{i \ge 1}$ are i.i.d. real random variables with generic copy $X \stackrel{d}{=} X_{1}$, so for any Borel-measurable $g$ the transformed sequence $(g(X_{i}))_{i \ge 1}$ is i.i.d. and `Theorem 7.4` applies whenever $\mathbb{E}\vert g(X)\vert < \infty$ (companion `hansen_2022_econometrics :: Theorem 6.2`). Additional domain conditions are required in items 3 and 5: item 3 requires $m \ge 0$ (using $0^{0} = 1$, or $\mathbb{P}[X = 0] = 0$ when $m < 0$), and item 5 requires $\mathbb{P}[X > 0] = 1$ so that $\log(X_{i})$ is real-valued almost surely. In items 6 and 7 no moment assumption on $X$ is needed because $X \ge 0$ a.s. implies $0 < (1 + X)^{-1} \le 1$ a.s. (hence $\mathbb{E}\vert(1 + X)^{-1}\vert \le 1 < \infty$), and $\vert\sin(X)\vert \le 1$ everywhere on $\mathbb{R}$ implies $\mathbb{E}\vert\sin(X)\vert \le 1 < \infty$.

**Note.** Section 7.7 Examples. Source passage: Ch_07/Ch_07.md, lines 193-201; manuscript p. 154.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (Section 7.8 Illustrating Chebyshev's)

**Depends on:** Theorem 7.1, Theorem 6.3

**Statement.**
The proof of the WLLN is based on Chebyshev's inequality. The beauty is that it applies to any distribution with a finite variance. A limitation is that the implied probability bounds can be quite imprecise.

Take the U.S. hourly wage distribution for which the variance is $\sigma^{2}=430$. Suppose we take a random sample of $n$ individuals, take the sample mean of the wages $\bar{X}_{n}$, and use this an an estimator of the expectation $\mu$. How accurate is the estimator? For example, how large would the sample size need to be in order for the probability to be less than $1 \%$ that $\bar{X}_{n}$ differs from the true value by less than $\$ 1$ ?

We know that $\mathbb{E}\left[\bar{X}_{n}\right]=\mu$ and $\operatorname{var}\left[\bar{X}_{n}\right]=\sigma^{2} / n=430 / n$. Chebyshev's inequality states that

$$
    \mathbb{P}\left[\left\vert\bar{X}_{n}-\mu\right\vert \geq 1\right]=\mathbb{P}\left[\left\vert\bar{X}_{n}-\mathbb{E}\left[\bar{X}_{n}\right]\right\vert \geq 1\right] \leq \operatorname{var}\left[\bar{X}_{n}\right]=\frac{430}{n} .
$$

This implies the following probability bounds

$$
    \mathbb{P}\left[\left\vert\bar{X}_{n}-\mu\right\vert \geq 1\right] \leq\left\{\begin{array}{ccc}
    1 & \text { if } & n=430 \cr
    0.5 & \text { if } & n=860 \cr
    0.25 & \text { if } & n=1720 \cr
    0.01 & \text { if } & n=43,000 .
    \end{array}\right.
$$

In order for the sample mean to be within \$1 of the true value with 99\% probability by Chebyshev's inequality, the sample size would have to be 43,000!

The reason why the sample size needs to be so large is that Chebyshev's inequality needs to hold for all possible distributions and threshold values. One way to intrepret this is that Chebyshev's inequality is conservative. The inequality is true but it can considerably overstate the probability.

Still, our calculations do illustrate the WLLN. The probability bound that $\bar{X}_{n}$ differs from $\mu$ by $\$ 1$ is steadily decreasing as $n$ increases.

**Note (printed slip).** The question asks for the probability to be less than 1% that the sample mean “differs from the true value by less than \$1”. The event bounded in the display that follows is a difference of at least \$1; read “differs from the true value by at least \$1”.

**Note (addendum).** Mathematical completion: Assuming an i.i.d. (or pairwise uncorrelated identically distributed) sample with $\sigma^{2} = \operatorname{var}[X_{1}] = 430 < \infty$ (hence finite mean $\mu = \mathbb{E}[X_{1}]$), `Theorem 7.1` gives $\mathbb{P}[\vert\bar{X}_{n} - \mu\vert \ge 1] \le 430 / n$; passing to complements gives $\mathbb{P}[\vert\bar{X}_{n} - \mu\vert \le 1] \ge \mathbb{P}[\vert\bar{X}_{n} - \mu\vert < 1] = 1 - \mathbb{P}[\vert\bar{X}_{n} - \mu\vert \ge 1] \ge 1 - 430 / n = 0.99$ at $n = 43{,}000$ (and $n \ge 43{,}001$ if a strict upper bound $\mathbb{P}[\vert\bar{X}_{n} - \mu\vert \ge 1] < 0.01$ is required). Chebyshev's $O(1 / \alpha)$ dependence on the tail level $\alpha = 0.01$ is conservative because it must accommodate heavy-tailed laws possessing only two moments (`Example (7.4 distribution tail probabilities)`): under the normal CLT approximation $\bar{X}_{n} - \mu \approx \mathrm{N}(0, 430 / n)$ (`Theorem 8.3`), $2(1 - \Phi(\sqrt{n / 430})) \le 0.01$ requires only $n \ge 430 z_{0.995}^{2} \approx 2{,}853.01$ ($n = 2{,}854$, ${15}$-fold smaller), and when $\vert X_{i} - \mu\vert \le M < \infty$ a.s. (or $X_{i}$ is sub-Gaussian), Hoeffding's and Bernstein's exponential concentration inequalities (Boucheron, Lugosi, and Massart (2013, Theorem 2.8); Boucheron, Lugosi, and Massart (2013, Corollary 2.11); Billingsley (1999, Theorem M20); `hansen_2022_econometrics :: Result (Bernstein's Inequality B.40)`) give $\mathbb{P}[\vert\bar{X}_{n} - \mu\vert \ge \delta] \le 2\exp(-\frac{n\delta^{2}}{2\sigma^{2} + 2M\delta / 3})$, requiring only $n = O(\ln(1 / \alpha))$ in $\alpha$.

**Note.** Section 7.8 Illustrating Chebyshev's. Source passage: Ch_07/Ch_07.md, lines 205-230; manuscript p. 154-155.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (7.10 continuity at a point)

**Depends on:** Definition 7.4

**Statement.**
In words, a function is continuous if small changes in an input result in small changes in the output. A function is discontinuous if small changes in an input result in large changes in the output. This is illustrated by Figure 7.2. Each panel displays a function; the one in panel (a) is continuous, the one in panel (b) is discontinuous.

Examine panel (a), which displays a continuous function $h(x)$. On the x-axis, the point $c$ is marked, and the set $\{\vert x-c\vert \leq \delta\}$ is marked by the parenthesis. On the y-axis, the point $h(c)$ is marked, and the set $\vert h(x)-h(c)\vert \leq \epsilon$ is marked by the brackets. The arrows show how any point in $[c-\delta, c+\delta]$ on the x-axis is mapped to a point on the y-axis inside the set $[h(c)-\epsilon, h(c)+\epsilon]$.

Examine panel (b), which displays a discontinuous function $h(x)$. The same sets are marked on the axes as in panel (a). The arrows show that for points in $[c-\delta, c)$ on the x-axis are mapped to points on the y-axis outside the set $[h(c)-\epsilon, h(c)+\epsilon]$. This holds for any $\delta$ due to the discontinuity at $c$. This means that small changes in $x$ result in large changes in $h(x)$.

*[Figure 7.2: image not reproduced; see manuscript p. 156.]*

(a) Continuous     (b) Discontinuous

Figure 7.2: Continuity

**Note (addendum).** Mathematical completion: Negating `Definition 7.4`, discontinuity of $h : D \to \mathbb{R}$ at $c \in D$ requires only that there exist some $\epsilon_{0} > 0$ such that for every $\delta > 0$ there is at least one $x \in D$ with $\vert x - c\vert \le \delta$ and $\vert h(x) - h(c)\vert > \epsilon_{0}$; panel (b) illustrates the special case of a left jump discontinuity ($\lim_{x \uparrow c} h(x) = L \ne h(c)$), where choosing $\epsilon \in (0, \vert L - h(c)\vert)$ makes every $x \in [c - \delta, c)$ map outside $[h(c) - \epsilon, h(c) + \epsilon]$ for sufficiently small $\delta > 0$.

**Note.** Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 272-276, 278-282; manuscript p. 155-156.

---

### Example (7.10 continuous transformations)

**Depends on:** Theorem 7.7

**Statement.**
For example, if $Z_{n} \xrightarrow[p]{ } c$ as $n \rightarrow \infty$ then

$$
    \begin{gathered}
    Z_{n}+a \underset{p}{\longrightarrow} c+a \cr
    a Z_{n} \underset{p}{\longrightarrow} a c \cr
    Z_{n}^{2} \xrightarrow[p]{ } c^{2}
    \end{gathered}
$$

as the functions $h(u)=u+a, h(u)=a u$, and $h(u)=u^{2}$ are continuous. Also

$$
    \frac{a}{Z_{n}} \underset{p}{\longrightarrow} \frac{a}{c}
$$

if $c \neq 0$. The condition $c \neq 0$ is important as the function $h(u)=a / u$ is not continuous at $u=0$.

**Note (addendum).** Mathematical completion: For the reciprocal $a / Z_{n}$ with $c \ne 0$, finite-sample distributions may still satisfy $\mathbb{P}[Z_{n} = 0] > 0$ (e.g., $Z_{n} \sim \operatorname{Bernoulli}(1 - 1/n) \xrightarrow{p} 1$); defining $h(u) = a / u$ for $u \ne 0$ and $h(0) = 0$ (matching division by zero in `Mathlib`) produces a Borel-measurable function on $\mathbb{R}$ that is continuous at $c \ne 0$ (since $\vert u - c\vert \le \vert c\vert / 2 \implies \vert u\vert \ge \vert c\vert / 2 > 0$, and $\mathbb{P}[Z_{n} = 0] \le \mathbb{P}[\vert Z_{n} - c\vert \ge \vert c\vert / 2] \to 0$). When $c = 0$ and $a \ne 0$, $a / Z_{n}$ fails to converge in probability in general (e.g., $Z_{n} = (-1)^{n} / n \xrightarrow{p} 0$ gives $a / Z_{n} = (-1)^{n} n a$).

**Note.** Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 290-306; manuscript p. 156-157.

---

### Example (7.10 mapping a convergent sequence)

**Depends on:** Example (7.10 continuity at a point), Theorem 7.7

**Statement.**
We can again use the graphs of Figure 7.2 to illustrate the point. Supose that $Z_{n} \xrightarrow[p]{ } c$ is displayed the $x$-axis and $Y_{n}=h\left(Z_{n}\right)$ on the $y$-axis. In panel (a) we see that for large $n, Z_{n}$ is within $\delta$ of the plim $c$. Thus the map $Y_{n}=h\left(Z_{n}\right)$ is within $\epsilon$ of $h(c)$. Hence $Y_{n} \xrightarrow[p]{ } h(c)$. In panel (b), however, this is not the case. While $Z_{n}$ is within $\delta$ of the plim $c$, the discontinuity at $c$ means that $Y_{n}$ is not within $\epsilon$ of $h(c)$. Hence $Y_{n}$ does not converge in probability to $h(c)$.

**Note (addendum).** Mathematical completion: In panel (b), discontinuity of $h$ at $c$ alone does not force $Y_{n} = h(Z_{n})$ to fail to converge in probability to $h(c)$: if $h(x) = \mathbb{1}\{x \ge c\}$ (which is right-continuous at $c$ with a left jump as in panel (b)) and $Z_{n} = c + 1 / n \to c$ (or $Z_{n} \sim U[c, c + 1/n]$), then $Z_{n} \xrightarrow{p} c$ and $Y_{n} = 1 = h(c)$ identically, so $Y_{n} \xrightarrow{p} h(c)$ still holds. For a left jump discontinuity where $\vert h(x) - h(c)\vert > \epsilon_{0}$ on $[c - \delta_{0}, c)$, $Y_{n}$ fails to converge in probability to $h(c)$ if and only if $\limsup_{n \to \infty} \mathbb{P}[Z_{n} \in [c - \delta, c)] > 0$ for small $\delta \in (0, \delta_{0}]$ (for instance when $Z_{n} \sim \mathrm{N}(c, 1/n)$, where $\mathbb{P}[Z_{n} \in [c - \delta, c)] \to 1 / 2$).

**Note.** Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 308-308; manuscript p. 157.

---

### Example (7.10 cube of the mean)

**Depends on:** Theorem 7.5, Theorem 7.7

**Statement.**
A convenient property about the CMT is that it does not require that the transformation possess any moments. Suppose that $X$ has a finite mean and variance but does not possess finite moments higher than two. Consider the parameter $\beta=\mu^{3}$ and its estimator $\widehat{\beta}=\bar{X}_{n}^{3}$. Since $\mathbb{E}\vert X\vert^{3}=\infty, \mathbb{E}\vert\widehat{\beta}\vert=\infty$. But since the sample mean $\bar{X}_{n}$ is consistent, $\bar{X}_{n} \xrightarrow[p]{ } \mu=\mathbb{E}[X]$. By an application of the continuous mapping theorem we obtain $\widehat{\beta} \underset{p}{\longrightarrow} \mu^{3}=\beta$. Thus $\widehat{\beta}$ is consistent even though it does not have a finite mean.

**Note (addendum).** Mathematical completion: Consistency $\widehat{\beta} = \bar{X}_{n}^{3} \xrightarrow{p} \mu^{3}$ holds under i.i.d. sampling with $\mathbb{E}\vert X\vert < \infty$ alone by `Theorem 7.5` and `Theorem 7.7` (finite variance is not needed). To prove the asserted non-integrability $\mathbb{E}\vert\widehat{\beta}\vert = \mathbb{E}\vert\bar{X}_{n}\vert^{3} = \infty$ for every $n \ge 1$ when $(X_{1}, \dots, X_{n})$ are i.i.d. with $\mathbb{E}\vert X_{1}\vert^{3} = \infty$ (note independence is essential: if $n = 2$ and $X_{2} = -X_{1}$, then $\bar{X}_{2} = 0$ has $\mathbb{E}\vert\bar{X}_{2}\vert^{3} = 0$), let $S_{n} = \sum_{i=1}^{n} X_{i}$ and $S_{-1} = \sum_{i=2}^{n} X_{i}$ (with $S_{-1} = 0$ for $n = 1$), and choose $M > 0$ large enough that $p_{M} = \mathbb{P}[\vert S_{-1}\vert \le M] > 0$. On $\{\vert S_{-1}\vert \le M\}$, $\vert X_{1}\vert \le \vert S_{n}\vert + M$ and convexity of $u \mapsto u^{3}$ on $[0, \infty)$ give $\vert X_{1}\vert^{3} \le 4\vert S_{n}\vert^{3} + 4M^{3}$; multiplying by $\mathbb{1}\{\vert S_{-1}\vert \le M\}$ and using independence of $X_{1}$ and $S_{-1}$ yields $p_{M}\mathbb{E}\vert X_{1}\vert^{3} = \mathbb{E}[\vert X_{1}\vert^{3}\mathbb{1}\{\vert S_{-1}\vert \le M\}] \le 4\mathbb{E}\vert S_{n}\vert^{3} + 4M^{3}p_{M}$, forcing $\mathbb{E}\vert S_{n}\vert^{3} = \infty$ and hence $\mathbb{E}\vert\bar{X}_{n}\vert^{3} = n^{-3}\mathbb{E}\vert S_{n}\vert^{3} = \infty$.

**Note.** Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 314-314; manuscript p. 157.

---

### Example (Section 7.11 continuous functions of moments)

**Depends on:** Theorem 7.8

**Statement.**
1. If $\mathbb{E}\vert X\vert<\infty, \bar{X}_{n}^{2} \xrightarrow[p]{ } \mu^{2}$.
2. If $\mathbb{E}\vert X\vert<\infty, \exp \left(\bar{X}_{n}\right) \xrightarrow[p]{ } \exp (\mu)$.
3. If $\mathbb{E}\vert X\vert<\infty, \log \left(\bar{X}_{n}\right) \xrightarrow[p]{ } \log (\mu)$.
4. If $\mathbb{E}\left[X^{2}\right]<\infty, \widehat{\sigma}^{2}=\frac{1}{n} \sum_{i=1}^{n} X_{i}^{2}-\bar{X}_{n}^{2} \xrightarrow[p]{ } \mathbb{E}\left[X^{2}\right]-\mu^{2}=\sigma^{2}$.
5. If $\mathbb{E}\left[X^{2}\right]<\infty, \widehat{\sigma}=\sqrt{\widehat{\sigma}^{2}} \xrightarrow[p]{ } \sqrt{\sigma^{2}}=\sigma$.
6. If $\mathbb{E}\left[X^{2}\right]<\infty$ and $\mathbb{E}[X] \neq 0, \widehat{\sigma} / \bar{X}_{n} \xrightarrow[p]{ } \sigma / \mathbb{E}[X]$.
7. If $\mathbb{E}\vert X\vert<\infty, \mathbb{E}\vert Y\vert<\infty$ and $\mathbb{E}[Y] \neq 0$, then $\bar{X}_{n} / \bar{Y}_{n} \xrightarrow[p]{ } \mathbb{E}[X] / \mathbb{E}[Y]$.

**Note (addendum).** Mathematical completion: Assume $(X_{i})_{i \ge 1}$ are i.i.d. copies of $X$ (and in item 7, $((X_{i}, Y_{i})^{\prime})_{i \ge 1}$ are i.i.d. in $\mathbb{R}^{2}$, or $(X_{i})_{i \ge 1}$ and $(Y_{i})_{i \ge 1}$ are each i.i.d. on a common probability space; companion `hansen_2022_econometrics :: Theorem 6.9`). Item 3 omits the essential condition $\mu = \mathbb{E}[X] > 0$: if ${\mu \le 0}$ (e.g., $X \sim \mathrm{N}(0, 1)$), $\log(\mu)$ is undefined in $\mathbb{R}$ (and even when $\mu > 0$, if $\mathbb{P}[\bar{X}_{n} \le 0] > 0$ at finite $n$, $\log$ must be extended measurably to $(-\infty, 0]$, with $\mathbb{P}[\bar{X}_{n} \le 0] \le \mathbb{P}[\vert\bar{X}_{n} - \mu\vert \ge \mu] \to 0$). In item 4, $\mathbb{E}[X^{2}] < \infty$ implies $\mathbb{E}\vert X\vert < \infty$, so `Theorem 7.8` applies to $g(x) = (x, x^{2})^{\prime}$ and $h(u_{1}, u_{2}) = u_{2} - u_{1}^{2}$; in item 5, $\widehat{\sigma}^{2} = n^{-1}\sum_{i=1}^{n}(X_{i} - \bar{X}_{n})^{2} \ge 0$ always lies in $D = [0, \infty)$, where $u \mapsto \sqrt{u}$ is continuous including at the boundary $\sigma^{2} = 0$; and in items 6–7, continuity of $(u_{1}, u_{2}) \mapsto u_{1} / u_{2}$ at $(\sigma, \mathbb{E}[X])$ and $(\mathbb{E}[X], \mathbb{E}[Y])$ holds under $\mathbb{E}[X] \ne 0$ and $\mathbb{E}[Y] \ne 0$ (defining $u_{1} / 0 := 0$ on vanishing-probability zero-denominator events).

**Note.** The examples use μ for the population mean and σ² for its variance. Section 7.11 Examples. Source passage: Ch_07/Ch_07.md, lines 318-324; manuscript p. 157.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (7.13 two-point convergence)

**Depends on:** Example (7.3 Example 1 continued), Definition 7.5

**Statement.**
Recall from Section 7.3 the example of a two-point distribution $\mathbb{P}\left[Z_{n}=0\right]=1-p_{n}$ and $\mathbb{P}\left[Z_{n}=a_{n}\right]=$ $p_{n}$. We showed that $Z_{n}$ converges in probability to zero if either $p_{n} \rightarrow 0$ or $a_{n} \rightarrow 0$. This allows, for example, for $a_{n} \rightarrow \infty$ so long as $p_{n} \rightarrow 0$. In contrast, in order for $Z_{n}$ to converge to zero almost surely it is necessary that $a_{n} \rightarrow 0$.

**Note (addendum).** The passage says that for the two-point sequence to converge to zero almost surely “it is necessary that a_n → 0”. That is not necessary in general: if the probabilities p_n are summable, Z_n is non-zero only finitely often with probability one (Borel-Cantelli), whatever a_n does.

**Note (addendum).** Mathematical completion: Because almost sure convergence depends on the joint law of $(Z_{n})_{n \ge 1}$ on $(\Omega, \mathscr{F}, \mathbb{P})$ rather than on marginals alone, the exact criterion depends on the coupling across $n$: under a comonotonic coupling $Z_{n} = a_{n}\mathbb{1}\{U \le p_{n}\}$ with $U \sim U[0, 1]$ and $p_{n} \to 0$, every $\omega$ with $U(\omega) > 0$ satisfies $U(\omega) > p_{n}$ for all sufficiently large $n$, giving $Z_{n} \xrightarrow{a.s.} 0$ even when $\sum_{n=1}^{\infty} p_{n} = \infty$ and $a_{n} \to \infty$ (e.g., $p_{n} = 1/n$, $a_{n} = n$). When $(Z_{n})_{n \ge 1}$ are mutually independent across $n$, the first and second Borel–Cantelli lemmas (Bass (2024, Lemma 21.9); Davidson (1994, Lemma 18.2)) show that $Z_{n} \xrightarrow{a.s.} 0$ holds if and only if $\sum_{n : \vert a_{n}\vert > \epsilon} p_{n} < \infty$ for every $\epsilon > 0$.

**Note.** Section 7.13 Almost Sure Convergence and the Strong Law. Source passage: Ch_07/Ch_07.md, lines 427-427; manuscript p. 159.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
