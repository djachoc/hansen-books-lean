<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch07.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 22 entries (22 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (7.2 limit of a sequence)

**Depends on:** Definition 7.1

**Statement.**
To illustrate, Figure 7.1 displays a sequence $a _ {n}$ against $n$. Also plotted are the limit $a$ and two bands of width $\delta$ about $a$. The point $n _ {\delta}$ at which the sequence satisfies $\left\vert a _ {n}-a\right\vert \leq \delta$ is marked.

*[Figure 7.1: image not reproduced; see manuscript p. 150.]*

Figure 7.1: Limit of a Sequence

**Note.** Section 7.2 Asymptotic Limits. Source passage: Ch_07/Ch_07.md, lines 25-25, 31-33; manuscript p. 149-150.

---

### Example (7.2 Example 1)

**Depends on:** Definition 7.1

**Statement.**
**Example 1**: $a _ {n}=n^{-1}$. Pick ${\delta\gt0}$. If $n \geq 1 / \delta$ then $\left\vert a _ {n}\right\vert=n^{-1} \leq \delta$. This means that the definition of convergence is satisfied with $a=0$ and $n _ {\delta}=1 / \delta$. Hence $a _ {n}$ converges to $a=0$.

**Note.** Section 7.2 Asymptotic Limits. Source passage: Ch_07/Ch_07.md, lines 27-27; manuscript p. 149.

---

### Example (7.2 Example 2)

**Depends on:** Definition 7.1

**Statement.**
**Example 2**: $a _ {n}=n^{-1}(-1)^{n}$. Again, if $n \geq 1 / \delta$ then $\left\vert a _ {n}\right\vert=n^{-1} \leq \delta$. Hence $a _ {n} \rightarrow 0$.

**Note.** Section 7.2 Asymptotic Limits. Source passage: Ch_07/Ch_07.md, lines 29-29; manuscript p. 149.

---

### Example (7.2 Example 3)

**Depends on:** Definition 7.1

**Statement.**
**Example 3**: $a _ {n}=\sin (\pi n / 8) / n$. Since the sine function is bounded below 1, $\left\vert a _ {n}\right\vert \leq n^{-1}$. Thus if $n \geq 1 / \delta$ then $\left\vert a _ {n}\right\vert=n^{-1} \leq \delta$. We conclude that $a _ {n}$ converges to zero.

**Note (printed slip).** The example prints “then &#124;a_n&#124; = n^{-1} ≤ δ”. For a_n = sin(πn/8)/n the relation is &#124;a_n&#124; ≤ n^{-1} ≤ δ, as in the bound stated just before it.

**Note.** Section 7.2 Asymptotic Limits. Source passage: Ch_07/Ch_07.md, lines 35-35; manuscript p. 150.

---

### Example (7.3 Example 1)

**Depends on:** none

**Statement.**
**Example 1**: $Z _ {n}$ has a two-point distribution with $ℙ\left[Z _ {n}=0\right]=1-p _ {n}$ and $ℙ\left[Z _ {n}=a _ {n}\right]=p _ {n}$. It seems sensible to describe $Z _ {n}$ as converging to 0 if either $p _ {n} \rightarrow 0$ or $a _ {n} \rightarrow 0$.

**Note.** Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 47-47; manuscript p. 150.

---

### Example (7.3 Example 2)

**Depends on:** none

**Statement.**
**Example 2**: $Z _ {n}=b _ {n} Z$ where $Z$ is a random variable. It seems sensible to describe $Z _ {n}$ as converging to 0 if $b _ {n} \rightarrow 0$.

**Note.** Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 49-49; manuscript p. 150.

---

### Example (7.3 Example 3)

**Depends on:** none

**Statement.**
**Example 3**: $Z _ {n}$ has variance $\sigma _ {n}^{2}$. It seems sensible to describe $Z _ {n}$ as converging to 0 if $\sigma _ {n}^{2} \rightarrow 0$.

**Note (addendum).** Mathematical completion: Having $\sigma _ {n}^{2} = \mathop{\mathrm{var}}\nolimits[Z _ {n}] \to 0$ implies $Z _ {n} \xrightarrow{p} 0$ only under the omitted centering condition $𝔼[Z _ {n}] = 0$ (or more generally $𝔼[Z _ {n}] \to 0$); without this condition, the constant sequence $Z _ {n} = 1$ has $\sigma _ {n}^{2} = 0 \to 0$ while $Z _ {n} \xrightarrow{p} 1 \ne 0$, and $Z _ {n} = (-1)^{n}$ has $\sigma _ {n}^{2} = 0 \to 0$ without converging in probability at all (compare `Theorem 7.2`, which centers $Z _ {n}$ by $𝔼[Z _ {n}]$).

**Note.** Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 51-51; manuscript p. 151.

---

### Example (7.3 Example 1 continued)

**Depends on:** Example (7.3 Example 1), Definition 7.2

**Statement.**
**Example 1**: Take any ${\delta\gt0}$. If $a _ {n} \rightarrow 0$ then for $n$ large enough, $a _ {n}\lt\delta$. Then $ℙ\left[\left\vert Z _ {n}\right\vert \leq \delta\right]=1$ so (7.1) holds. If $p _ {n} \rightarrow 0$ then regardless of the sequence $a _ {n}, ℙ\left[\left\vert Z _ {n}\right\vert \leq \delta\right] \geq 1-p _ {n} \rightarrow 1$. Hence we see that either $a _ {n} \rightarrow 0$ or $p _ {n} \rightarrow 0$ is sufficient for (7.1) as we had intuitively expected.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

**Note (addendum).** Mathematical completion: Well-posedness of the two-point law requires $p _ {n} \in [0, 1]$ and $a _ {n} \in ℝ$ for all $n \ge 1$. In the case $a _ {n} \to 0$, one needs $\vert a _ {n}\vert \le \delta$ (rather than the printed $a _ {n} \lt \delta$, which holds for $a _ {n} = -2\delta$ while $\vert Z _ {n}\vert = 2\delta \gt \delta$) for $n$ sufficiently large, so that $\lbrace Z _ {n} \in \lbrace0, a _ {n}\rbrace\rbrace \subseteq \lbrace\vert Z _ {n}\vert \le \delta\rbrace$ gives $ℙ[\vert Z _ {n}\vert \le \delta] = 1$. In the case $p _ {n} \to 0$, event inclusion $\lbrace Z _ {n} = 0\rbrace \subseteq \lbrace\vert Z _ {n}\vert \le \delta\rbrace$ gives $1 - p _ {n} \le ℙ[Z _ {n} = 0] \le ℙ[\vert Z _ {n}\vert \le \delta] \le 1$ (including when $a _ {n} = 0$, where $ℙ[Z _ {n} = 0] = 1$), so $ℙ[\vert Z _ {n}\vert \le \delta] \to 1$ by the squeeze theorem. More generally, $Z _ {n} \xrightarrow{p} 0$ holds for this family if and only if $\min(\vert a _ {n}\vert, p _ {n}) \to 0$ as $n \to \infty$.

**Note.** Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 77-77; manuscript p. 151.

---

### Example (7.3 Example 2 continued)

**Depends on:** Example (7.3 Example 2), Definition 7.2

**Statement.**
**Example 2**: Take any ${\delta\gt0}$ and any ${\epsilon\gt0}$. Since $Z$ is a random variable it has a distribution function $F(x)$. A distribution function has the property that there is a number $B$ sufficiently large so that $F(B) \geq 1-\epsilon$ and $F(-B) \leq \epsilon$. If $b _ {n} \rightarrow 0$ then there is an $n$ large enough so that $\delta / b _ {n} \geq B$. Then

$$
    \begin{aligned}
    ℙ\left[\left\vert Z _ {n}\right\vert \leq \delta\right] & =ℙ\left[\vert Z\vert \leq \delta / b _ {n}\right] \cr
    & =F\left(\delta / b _ {n}\right)-F\left(-\delta / b _ {n}\right) \cr
    & \geq F(B)-F(-B) \cr
    & \geq 1-2 \epsilon .
    \end{aligned}
$$

Since $\epsilon$ is arbitrary this means $ℙ\left[\left\vert Z _ {n}\right\vert \leq \delta\right] \rightarrow 1$ so (7.1) holds.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

**Note (addendum).** Mathematical completion: Three adjustments make the CDF derivation valid for arbitrary sequences $b _ {n} \to 0$ and arbitrary distributions $F(x) = ℙ[Z \le x]$: (1) $b _ {n}$ may be negative or zero, so $\delta / b _ {n}$ must be replaced by $M _ {n} = \delta / \vert b _ {n}\vert$ when $b _ {n} \ne 0$, while for $b _ {n} = 0$ we have $Z _ {n} = 0$ and $ℙ[\vert Z _ {n}\vert \le \delta] = 1$ directly; (2) for a general right-continuous CDF $F$ that may have a point mass at $-M _ {n}$, $ℙ[\vert Z\vert \le M _ {n}] = F(M _ {n}) - \lim _ {u \uparrow -M _ {n}} F(u) = F(M _ {n}) - F(-M _ {n}) + ℙ[Z = -M _ {n}]$, so the second line is an inequality $ℙ[\vert Z\vert \le M _ {n}] \ge ℙ[-M _ {n} \lt Z \le M _ {n}] = F(M _ {n}) - F(-M _ {n})$ rather than an equality whenever $ℙ[Z = -M _ {n}] \gt 0$; and (3) given ${\epsilon \gt 0}$, using $\lim _ {x \to +\infty} F(x) = 1$ and $\lim _ {x \to -\infty} F(x) = 0$ (Bass (2024, Proposition 21.1)) to choose $B \gt 0$ with $F(B) \ge 1 - \epsilon$ and $F(-B) \le \epsilon$, and choosing $N$ so that $\vert b _ {n}\vert \le \delta / B$ for all $n \ge N$, monotonicity of $F$ yields $1 \ge ℙ[\vert Z _ {n}\vert \le \delta] \ge 1 - 2\epsilon$ for all $n \ge N$, proving $\lim _ {n \to \infty} ℙ[\vert Z _ {n}\vert \le \delta] = 1$ (a special case of Slutsky's product rule $b _ {n}Z = o _ {p}(1)O _ {p}(1) = o _ {p}(1)$; Bass (2024, Proposition 21.32); `hansen_2022_econometrics :: Result (6.7 stochastic order arithmetic)`).

**Note.** Section 7.3 Convergence in Probability. Source passage: Ch_07/Ch_07.md, lines 79-90; manuscript p. 151-152.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (7.4 distribution tail probabilities)

**Depends on:** none

**Statement.**
Take any random variable $X$ with finite mean $\mu$ and finite variance. We want to bound the probability $ℙ[\vert X-\mu\vert\gt\delta]$ for all distributions and all $\delta$.
We can calculate the probability for known distributions. If $X$ is standard normal, then $ℙ[\vert X\vert\gt\delta]=2(1-\Phi(\delta))$. If logistic, then $ℙ[\vert X\vert\gt\delta]=2(1+\exp (\delta))^{-1}$. If Pareto, then $ℙ[\vert X\vert\gt\delta]=\delta^{-\alpha}$. The last example has the slowest rate of convergence as $\delta$ increases because it is a power law rather than exponential. The rate is slowest for small $\alpha$. The restriction to distributions with a finite variance requires the Pareto parameter to satisfy ${\alpha\gt2}$. We deduce that the slowest rate of convergence is attained at the bound. This means that among the examples considered the worst case for the probability bound is $ℙ[\vert X\vert\gt\delta] \simeq \delta^{-2}$.

**Note (addendum).** Mathematical completion: For $X \sim \mathrm{N}(0, 1)$ and standard logistic $X$ (`Definition (3.15 logistic distribution)`, both having $\mu = 0$), the two-sided formulas $ℙ[\vert X\vert \gt \delta] = 2(1 - \Phi(\delta)) \le 2\exp(-\delta^{2} / 2)$ (`hansen_2022_econometrics :: Result (Gaussian Tail Inequality (Chernoff Bound) B.39)`) and $ℙ[\vert X\vert \gt \delta] = 2(1 + \exp(\delta))^{-1}$ hold for ${\delta \ge 0}$. Under `Definition (3.21 Pareto distribution)` and `Result (3.21 Pareto moments)`, $X \sim \mathop{\mathrm{Pareto}}\nolimits(\alpha, \beta)$ with $\beta = 1$ and ${\alpha \gt 2}$ has support $[1, \infty)$ and nonzero mean $\mu = \alpha / (\alpha - 1) \in (1, 2)$, so $ℙ[\vert X\vert \gt \delta] = \delta^{-\alpha}$ gives the uncentered tail for ${\delta \ge 1}$, whereas the centered tail for $\delta \ge 1 / (\alpha - 1)$ is $ℙ[\vert X - \mu\vert \gt \delta] = (\mu + \delta)^{-\alpha} \sim \delta^{-\alpha}$ as $\delta \to \infty$ (a symmetrized Pareto $X = S Y$ with independent $ℙ[S = \pm 1] = 1/2$ and $Y \sim \mathop{\mathrm{Pareto}}\nolimits(\alpha, 1)$ has $\mu = 0$, $\mathop{\mathrm{var}}\nolimits[X] = \alpha / (\alpha - 2) \lt \infty$ for ${\alpha \gt 2}$, and exact $ℙ[\vert X - \mu\vert \gt \delta] = \delta^{-\alpha}$ for ${\delta \ge 1}$). Finally, $\alpha = 2$ has $\mathop{\mathrm{var}}\nolimits[X] = \infty$, so $\delta^{-2}$ is the infimum of tail exponents over ${\lbrace\alpha \gt 2\rbrace}$ rather than attained within the finite-variance Pareto family; across all distributions with variance $\sigma^{2} \in (0, \delta^{2}]$, however, Chebyshev's bound $ℙ[\vert X - \mu\vert \ge \delta] \le \sigma^{2} / \delta^{2}$ is attained with equality at any fixed ${\delta \gt 0}$ by the three-point law $ℙ[X - \mu = \pm\delta] = \sigma^{2} / (2\delta^{2})$ and $ℙ[X - \mu = 0] = 1 - \sigma^{2} / \delta^{2}$.

**Note.** Chapter 3 gives the distribution functions used here, including the standard normal distribution function Φ and the Pareto shape parameter α. Section 7.4 Chebyshev's Inequality. Source passage: Ch_07/Ch_07.md, lines 96-97; manuscript p. 152.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (7.4 Example 3 continued)

**Depends on:** Example (7.3 Example 3), Definition 7.2, Theorem 7.1

**Statement.**
Now return to Example 3 from Section 7.3. By Chebyshev's inequality and the assumption $\sigma _ {n}^{2} \rightarrow 0$

$$
    ℙ\left[\left\vert Z _ {n}-𝔼\left[Z _ {n}\right]\right\vert\gt\delta\right] \leq \frac{\sigma _ {n}^{2}}{\delta^{2}} \rightarrow 0 .
$$

This is the same as (7.1). Hence $\sigma _ {n}^{2} \rightarrow 0$ is sufficient for (7.1).

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

**Note (addendum).** Mathematical completion: Assuming $𝔼[Z _ {n}^{2}] \lt \infty$ (at least for all sufficiently large $n$) and ${\delta \gt 0}$, event inclusion $\lbrace\vert Z _ {n} - 𝔼[Z _ {n}]\vert \gt \delta\rbrace \subseteq \lbrace\vert Z _ {n} - 𝔼[Z _ {n}]\vert \ge \delta\rbrace$ and `Theorem 7.1` yield $0 \le ℙ[\vert Z _ {n} - 𝔼[Z _ {n}]\vert \gt \delta] \le \sigma _ {n}^{2} / \delta^{2} \to 0$. Note that in (7.1) the target $c$ must not depend on $n$, so this establishes (7.1) for the centered sequence $Z _ {n} - 𝔼[Z _ {n}]$ with $c = 0$ (i.e., $Z _ {n} - 𝔼[Z _ {n}] \xrightarrow{p} 0$, as stated in `Theorem 7.2`); for the uncentered sequence $Z _ {n}$ to satisfy $Z _ {n} \xrightarrow{p} c$, one additionally needs $𝔼[Z _ {n}] \to c$ (in particular $𝔼[Z _ {n}] \to 0$ for $c = 0$ in `Example (7.3 Example 3)`).

**Note.** Section 7.4 Chebyshev's Inequality. Source passage: Ch_07/Ch_07.md, lines 120-126; manuscript p. 152.

---

### Example (7.6 Example 1)

**Depends on:** Theorem 7.4

**Statement.**
**Example 1:** Assume the observations have the structure $X _ {i}=Z+U _ {i}$ where $Z$ is a common component and $U _ {i}$ is an individual-specific component. Suppose that $Z$ and $U _ {i}$ are independent, and that $U _ {i}$ are i.i.d. with $𝔼[U]=0$. Then

$$
    \bar{X} _ {n}=Z+\bar{U} _ {n} \xrightarrow[p]{ } Z .
$$

The sample mean converges in probability but not to the population mean. Instead it converges to the common component $Z$. This holds regardless of the relative variances of $Z$ and $U$.

This example shows the importance of the assumption of independence across the observations. Violations of independence can lead to a violation of the WLLN.

**Note (addendum).** Mathematical completion: Assume $Z$ and $(U _ {i}) _ {i \ge 1}$ are defined on a common probability space $(\Omega, ℱ, ℙ)$ with $𝔼\vert U _ {1}\vert \lt \infty$, $𝔼[U _ {1}] = 0$, and $𝔼\vert Z\vert \lt \infty$ (so $𝔼[X _ {i}] = 𝔼[Z]$ exists; finite variances are not required), and assume $Z$ is non-degenerate ($ℙ[Z = 𝔼[Z]] \lt 1$, since if $Z = \mu$ a.s. then $\bar{X} _ {n} \xrightarrow{p} \mu$ still satisfies the WLLN). Structurally, $(X _ {i}) _ {i \ge 1}$ is an exchangeable sequence that is conditionally i.i.d. given $\sigma(Z)$ (de Finetti's theorem, Kallenberg (2005, Theorem 1.1)), making $(X _ {i})$ strictly stationary but non-ergodic (`hansen_2022_econometrics :: Definition (14.7 time-shift invariant and trivial events)`). Here $\bar{X} _ {n} \xrightarrow{p} Z$ denotes convergence in probability to the random limit $Z$: because $\vert\bar{X} _ {n} - Z\vert = \vert\bar{U} _ {n}\vert$ identically on $\Omega$, `Theorem 7.4` applied to $(U _ {i}) _ {i \ge 1}$ gives $ℙ[\vert\bar{X} _ {n} - Z\vert \gt \delta] = ℙ[\vert\bar{U} _ {n}\vert \gt \delta] \to 0$ for every ${\delta \gt 0}$ (and $\bar{X} _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} Z$ by `Theorem 7.12`). When $ℙ[Z = c] \lt 1$ for every $c \in ℝ$, picking ${\delta \gt 0}$ with $\eta = ℙ[\vert Z - c\vert \gt 2\delta] \gt 0$ yields $ℙ[\vert\bar{X} _ {n} - c\vert \gt \delta] \ge ℙ[\vert Z - c\vert \gt 2\delta] - ℙ[\vert\bar{U} _ {n}\vert \gt \delta] \to \eta \gt 0$, proving $\bar{X} _ {n}$ cannot converge in probability to $𝔼[X]$ (or to any constant).

**Note.** Section 7.6 Counter-Examples. Source passage: Ch_07/Ch_07.md, lines 167-175; manuscript p. 153.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kallenberg, Olav (2005): *Probabilistic Symmetries and Invariance Principles*, Springer. · [DOI 10.1007/0-387-28861-9](https://doi.org/10.1007/0-387-28861-9) · [ISBN 978-0-387-25115-8](https://openlibrary.org/isbn/9780387251158)

---

### Example (7.6 Example 2)

**Depends on:** none

**Statement.**
**Example 2:** Assume the observations are independent but have different variances. Suppose that $\mathop{\mathrm{var}}\nolimits\left[X _ {i}\right]=$ 1 for $i \leq n / 2$ and $\mathop{\mathrm{var}}\nolimits\left[X _ {i}\right]=n$ for $i\gt n / 2$. (Thus half of the observations have a much larger variance than the other half.) Then $\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=\left(n / 2+n^{2} / 2\right) / n^{2} \rightarrow 1 / 2$ does not converge to zero. $\bar{X} _ {n}$ does not converge in probability.

This example shows the importance of the "identical distribution" assumption. With sufficient heterogeneity the WLLN can fail.

**Note (addendum).** The example concludes that the sample mean “does not converge in probability” from the fact that its variance tends to 1/2. A variance that does not vanish shows that the variance criterion (Theorem 7.2) cannot be applied; by itself it does not rule out convergence in probability.

**Note (addendum).** Mathematical completion: Because the cutoff $i \le n / 2$ depends on $n$, the specification defines a triangular array $(X _ {n,i}) _ {1 \le i \le n}$ of row-wise independent random variables with $\mathop{\mathrm{var}}\nolimits[X _ {n,i}] = 1$ for $1 \le i \le \lfloor n / 2 \rfloor$ and $\mathop{\mathrm{var}}\nolimits[X _ {n,i}] = n$ for $\lfloor n / 2 \rfloor \lt i \le n$, giving $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] = (\lfloor n / 2 \rfloor + n\lceil n / 2 \rceil) / n^{2} \to 1 / 2$ for both even and odd $n$ (violating the uncorrelated $L^{2}$-WLLN variance condition $n^{-2}\sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits[X _ {n,i}] \to 0$ of Davidson (1994, Theorem 19.1)). To exhibit genuine non-convergence under this variance schedule, take independent $X _ {n,i} \sim \mathrm{N}(0, 1)$ for $i \le \lfloor n / 2 \rfloor$ and $X _ {n,i} \sim \mathrm{N}(0, n)$ for $i \gt \lfloor n / 2 \rfloor$: then $\bar{X} _ {n} \sim \mathrm{N}(0, v _ {n})$ with $v _ {n} \to 1 / 2$, so $\limsup _ {n \to \infty} ℙ[\vert\bar{X} _ {n} - c\vert \le \delta] \le ℙ[\vert\mathrm{N}(0, 1/2)\vert \le \delta] \lt 1$ for every $c \in ℝ$ and ${\delta \gt 0}$ (likewise for the single sequence $X _ {i} \sim \mathrm{N}(0, 2i)$ independently, where $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] = 1 + 1/n \to 1$). Conversely, to confirm that $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] \to 1 / 2$ alone does not preclude convergence in probability, keep $ℙ[X _ {n,i} = \pm 1] = 1/2$ for $i \le \lfloor n / 2 \rfloor$ and set $ℙ[X _ {n,i} = \pm n^{3/2}] = 1 / (2n^{2})$, $ℙ[X _ {n,i} = 0] = 1 - 1 / n^{2}$ for $i \gt \lfloor n / 2 \rfloor$: then $𝔼[X _ {n,i}] = 0$ and $\mathop{\mathrm{var}}\nolimits[X _ {n,i}] = n$, yet $ℙ[\exists i \gt \lfloor n / 2 \rfloor : X _ {n,i} \ne 0] \le \lceil n / 2 \rceil / n^{2} \to 0$, so $\bar{X} _ {n} \xrightarrow{p} 0$ despite $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] \to 1 / 2$.

**Note.** Section 7.6 Counter-Examples. Source passage: Ch_07/Ch_07.md, lines 177-179; manuscript p. 153.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Example (7.6 Example 3)

**Depends on:** none

**Statement.**
**Example 3:** Assume the observations are i.i.d. Cauchy with density $f(x)=1 /\left(\pi\left(1+x^{2}\right)\right)$. The assumption $𝔼\vert X\vert\lt\infty$ fails. The characteristic function of the Cauchy distribution ${ }^{1}$ is $C(t)=\exp (-\vert t\vert)$. This result means that the characteristic function of $\bar{X} _ {n}$ is

$$
    𝔼\left[\exp \left(i t \bar{X} _ {n}\right)\right]=\prod _ {i=1}^{n} 𝔼\left[\exp \left(\frac{i t X _ {i}}{n}\right)\right]=C\left(\frac{t}{n}\right)^{n}=\exp \left(-\left\vert\frac{t}{n}\right\vert\right)^{n}=\exp (-\vert t\vert)=C(t) .
$$

This is the characteristic function of $X$. Hence $\bar{X} _ {n} \sim$ Cauchy has the same distribution as $X$. Thus $\bar{X} _ {n}$ does not converge in probability.

This example shows the importance of the finite mean assumption. If $𝔼\vert X\vert\lt\infty$ fails the sample mean will not converge in probability to a finite value.

${ }^{1}$ Finding the characteristic function of the Cauchy distribution is an exercise in advanced calculus so is not presented here.

**Note (addendum).** The closing sentence says that if E&#124;X&#124; < ∞ fails the sample mean will not converge in probability to a finite value. The Cauchy calculation shows this for the Cauchy case; a finite absolute mean is sufficient for the WLLN (Theorem 7.4), and its failure alone does not imply non-convergence.

**Note (addendum).** Mathematical completion: Four analytical steps substantiate the Cauchy example (Davidson (1994, Example 18.18)) and clarify the $𝔼\vert X\vert = \infty$ boundary: (1) $𝔼\vert X\vert = \frac{2}{\pi}\lim _ {M \to \infty} \int _ {0}^{M} \frac{x}{1 + x^{2}}\thinspace dx = \frac{1}{\pi}\lim _ {M \to \infty} \ln(1 + M^{2}) = \infty$; (2) to derive $C(t) = e^{-\vert t\vert}$ without contour integration, note $\int _ {-\infty}^{\infty} e^{ixu}\frac{1}{2}e^{-\vert u\vert}\thinspace du = \frac{1}{2}(\frac{1}{1 - ix} + \frac{1}{1 + ix}) = \frac{1}{1 + x^{2}}$, so for any ${\epsilon \gt 0}$, Fubini's Theorem (`Theorem A.23`) gives $\frac{1}{\pi}\int _ {-\infty}^{\infty} \frac{e^{itx - \epsilon\vert x\vert}}{1 + x^{2}}\thinspace dx = \int _ {-\infty}^{\infty} e^{-\vert u\vert}\frac{\epsilon}{\pi(\epsilon^{2} + (t + u)^{2})}\thinspace du \to e^{-\vert t\vert}$ as ${\epsilon \downarrow 0}$ by `Theorem A.26`; (3) uniqueness of characteristic functions (van der Vaart (1998, Lemma 2.15)) implies $\bar{X} _ {n} \sim \mathop{\mathrm{Cauchy}}\nolimits$, whence for every $c \in ℝ$, $ℙ[\vert\bar{X} _ {n} - c\vert \le 1] = \frac{1}{\pi}(\arctan(c + 1) - \arctan(c - 1)) \le \frac{1}{2} \lt 1$, ruling out $\bar{X} _ {n} \xrightarrow{p} c$; and (4) $𝔼\vert X _ {1}\vert = \infty$ does not by itself rule out $\bar{X} _ {n} \xrightarrow{p} \mu \in ℝ$ (by van der Vaart (1998, Proposition 2.16), i.i.d. $\bar{X} _ {n} \xrightarrow{p} \mu$ holds iff the characteristic function is differentiable at ${0}$ with $\varphi _ {X}^{\prime}(0) = i\mu$, whereas $𝔼\vert X _ {1}\vert = \infty$ always rules out $\bar{X} _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} \mu$ by Kolmogorov's converse in `Theorem 7.12`): let $(X _ {i}) _ {i \ge 1}$ be i.i.d. symmetric with $ℙ[X _ {1} \gt x] = ℙ[X _ {1} \lt -x] = (2x\ln x)^{-1}$ for $x \ge e$, $ℙ[0 \lt \vert X _ {1}\vert \le e] = 0$, and $ℙ[X _ {1} = 0] = 1 - e^{-1}$. Then $𝔼\vert X _ {1}\vert \ge \int _ {e}^{\infty} (x\ln x)^{-1}\thinspace dx = \infty$, yet on $(e, \infty)$ $\vert X _ {1}\vert$ has density $\frac{\ln x + 1}{x^{2}(\ln x)^{2}} \le \frac{2}{x^{2}\ln x}$, so for $n \ge 8 \gt e^{2}$ truncating $\widetilde{X} _ {n,i} = X _ {i}\mathbb{1}\lbrace\vert X _ {i}\vert \le n\rbrace$ gives $ℙ[\bar{X} _ {n} \ne \bar{\widetilde{X}} _ {n}] \le nℙ[\vert X _ {1}\vert \gt n] = (\ln n)^{-1} \to 0$ and $\mathop{\mathrm{var}}\nolimits[\bar{\widetilde{X}} _ {n}] \le n^{-1}(\int _ {e}^{\sqrt{n}} \frac{2}{\ln x}\thinspace dx + \int _ {\sqrt{n}}^{n} \frac{2}{\ln x}\thinspace dx) \le 2n^{-1/2} + 4(\ln n)^{-1} \to 0$, yielding $\bar{X} _ {n} \xrightarrow{p} 0$.

**Note.** Section 7.6 Counter-Examples. Source passage: Ch_07/Ch_07.md, lines 181-189, 730-730; manuscript p. 154.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (Section 7.7 sample moments)

**Depends on:** Theorem 7.4

**Statement.**
The WLLN can be used to establish the convergence in probability of many sample moments.

1. If $𝔼\vert X\vert\lt\infty, \frac{1}{n} \sum _ {i=1}^{n} X _ {i} \xrightarrow[p]{ } 𝔼[X]$
2. If $𝔼\left[X^{2}\right]\lt\infty, \frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2} \xrightarrow[p]{ } 𝔼\left[X^{2}\right]$
3. If $𝔼\vert X\vert^{m}\lt\infty, \frac{1}{n} \sum _ {i=1}^{n}\left\vert X _ {i}\right\vert^{m} \xrightarrow[p]{ } 𝔼\vert X\vert^{m}$
4. If $𝔼[\exp (X)]\lt\infty, \frac{1}{n} \sum _ {i=1}^{n} \exp \left(X _ {i}\right) \xrightarrow[p]{ } 𝔼[\exp (X)]$
5. If $𝔼\vert\log (X)\vert\lt\infty, \frac{1}{n} \sum _ {i=1}^{n} \log \left(X _ {i}\right) \xrightarrow[p]{ } 𝔼[\log (X)]$
6. For $X _ {i} \geq 0, \frac{1}{n} \sum _ {i=1}^{n} \frac{1}{1+X _ {i}} \xrightarrow[p]{ } 𝔼\left[\frac{1}{1+X}\right]$
7. $\frac{1}{n} \sum _ {i=1}^{n} \sin \left(X _ {i}\right) \xrightarrow[p]{ } 𝔼[\sin (X)]$.

**Note (addendum).** Mathematical completion: Throughout items 1–7, assume $(X _ {i}) _ {i \ge 1}$ are i.i.d. real random variables with generic copy $X \stackrel{d}{=} X _ {1}$, so for any Borel-measurable $g$ the transformed sequence $(g(X _ {i})) _ {i \ge 1}$ is i.i.d. and `Theorem 7.4` applies whenever $𝔼\vert g(X)\vert \lt \infty$ (companion `hansen_2022_econometrics :: Theorem 6.2`). Additional domain conditions are required in items 3 and 5: item 3 requires $m \ge 0$ (using $0^{0} = 1$, or $ℙ[X = 0] = 0$ when $m \lt 0$), and item 5 requires $ℙ[X \gt 0] = 1$ so that $\log(X _ {i})$ is real-valued almost surely. In items 6 and 7 no moment assumption on $X$ is needed because $X \ge 0$ a.s. implies $0 \lt (1 + X)^{-1} \le 1$ a.s. (hence $𝔼\vert(1 + X)^{-1}\vert \le 1 \lt \infty$), and $\vert\sin(X)\vert \le 1$ everywhere on $ℝ$ implies $𝔼\vert\sin(X)\vert \le 1 \lt \infty$.

**Note.** Section 7.7 Examples. Source passage: Ch_07/Ch_07.md, lines 193-201; manuscript p. 154.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (Section 7.8 Illustrating Chebyshev's)

**Depends on:** Theorem 7.1, Theorem 6.3

**Statement.**
The proof of the WLLN is based on Chebyshev's inequality. The beauty is that it applies to any distribution with a finite variance. A limitation is that the implied probability bounds can be quite imprecise.

Take the U.S. hourly wage distribution for which the variance is $\sigma^{2}=430$. Suppose we take a random sample of $n$ individuals, take the sample mean of the wages $\bar{X} _ {n}$, and use this an an estimator of the expectation $\mu$. How accurate is the estimator? For example, how large would the sample size need to be in order for the probability to be less than $1 {\char"25}$ that $\bar{X} _ {n}$ differs from the true value by less than ${\char"24} 1$ ?

We know that $𝔼\left[\bar{X} _ {n}\right]=\mu$ and $\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=\sigma^{2} / n=430 / n$. Chebyshev's inequality states that

$$
    ℙ\left[\left\vert\bar{X} _ {n}-\mu\right\vert \geq 1\right]=ℙ\left[\left\vert\bar{X} _ {n}-𝔼\left[\bar{X} _ {n}\right]\right\vert \geq 1\right] \leq \mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=\frac{430}{n} .
$$

This implies the following probability bounds

$$
    ℙ\left[\left\vert\bar{X} _ {n}-\mu\right\vert \geq 1\right] \leq\left\lbrace\begin{array}{ccc}
    1 & \text { if } & n=430 \cr
    0.5 & \text { if } & n=860 \cr
    0.25 & \text { if } & n=1720 \cr
    0.01 & \text { if } & n=43,000 .
    \end{array}\right.
$$

In order for the sample mean to be within &#8203;\$1 of the true value with 99\% probability by Chebyshev's inequality, the sample size would have to be 43,000!

The reason why the sample size needs to be so large is that Chebyshev's inequality needs to hold for all possible distributions and threshold values. One way to intrepret this is that Chebyshev's inequality is conservative. The inequality is true but it can considerably overstate the probability.

Still, our calculations do illustrate the WLLN. The probability bound that $\bar{X} _ {n}$ differs from $\mu$ by ${\char"24} 1$ is steadily decreasing as $n$ increases.

**Note (printed slip).** The question asks for the probability to be less than 1% that the sample mean “differs from the true value by less than &#8203;\$1”. The event bounded in the display that follows is a difference of at least &#8203;\$1; read “differs from the true value by at least &#8203;\$1”.

**Note (addendum).** Mathematical completion: Assuming an i.i.d. (or pairwise uncorrelated identically distributed) sample with $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[X _ {1}] = 430 \lt \infty$ (hence finite mean $\mu = 𝔼[X _ {1}]$), `Theorem 7.1` gives $ℙ[\vert\bar{X} _ {n} - \mu\vert \ge 1] \le 430 / n$; passing to complements gives $ℙ[\vert\bar{X} _ {n} - \mu\vert \le 1] \ge ℙ[\vert\bar{X} _ {n} - \mu\vert \lt 1] = 1 - ℙ[\vert\bar{X} _ {n} - \mu\vert \ge 1] \ge 1 - 430 / n = 0.99$ at $n = 43{,}000$ (and $n \ge 43{,}001$ if a strict upper bound $ℙ[\vert\bar{X} _ {n} - \mu\vert \ge 1] \lt 0.01$ is required). Chebyshev's $O(1 / \alpha)$ dependence on the tail level $\alpha = 0.01$ is conservative because it must accommodate heavy-tailed laws possessing only two moments (`Example (7.4 distribution tail probabilities)`): under the normal CLT approximation $\bar{X} _ {n} - \mu \approx \mathrm{N}(0, 430 / n)$ (`Theorem 8.3`), $2(1 - \Phi(\sqrt{n / 430})) \le 0.01$ requires only $n \ge 430 z _ {0.995}^{2} \approx 2{,}853.01$ ($n = 2{,}854$, ${15}$-fold smaller), and when $\vert X _ {i} - \mu\vert \le M \lt \infty$ a.s. (or $X _ {i}$ is sub-Gaussian), Hoeffding's and Bernstein's exponential concentration inequalities (Boucheron, Lugosi, and Massart (2013, Theorem 2.8); Boucheron, Lugosi, and Massart (2013, Corollary 2.11); Billingsley (1999, Theorem M20); `hansen_2022_econometrics :: Result (Bernstein's Inequality B.40)`) give $ℙ[\vert\bar{X} _ {n} - \mu\vert \ge \delta] \le 2\exp(-\frac{n\delta^{2}}{2\sigma^{2} + 2M\delta / 3})$, requiring only $n = O(\ln(1 / \alpha))$ in $\alpha$.

**Note.** Section 7.8 Illustrating Chebyshev's. Source passage: Ch_07/Ch_07.md, lines 205-230; manuscript p. 154-155.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (7.10 continuity at a point)

**Depends on:** Definition 7.4

**Statement.**
In words, a function is continuous if small changes in an input result in small changes in the output. A function is discontinuous if small changes in an input result in large changes in the output. This is illustrated by Figure 7.2. Each panel displays a function; the one in panel (a) is continuous, the one in panel (b) is discontinuous.

Examine panel (a), which displays a continuous function $h(x)$. On the x-axis, the point $c$ is marked, and the set $\lbrace\vert x-c\vert \leq \delta\rbrace$ is marked by the parenthesis. On the y-axis, the point $h(c)$ is marked, and the set $\vert h(x)-h(c)\vert \leq \epsilon$ is marked by the brackets. The arrows show how any point in $[c-\delta, c+\delta]$ on the x-axis is mapped to a point on the y-axis inside the set $[h(c)-\epsilon, h(c)+\epsilon]$.

Examine panel (b), which displays a discontinuous function $h(x)$. The same sets are marked on the axes as in panel (a). The arrows show that for points in $[c-\delta, c)$ on the x-axis are mapped to points on the y-axis outside the set $[h(c)-\epsilon, h(c)+\epsilon]$. This holds for any $\delta$ due to the discontinuity at $c$. This means that small changes in $x$ result in large changes in $h(x)$.

*[Figure 7.2: image not reproduced; see manuscript p. 156.]*

(a) Continuous     (b) Discontinuous

Figure 7.2: Continuity

**Note (addendum).** Mathematical completion: Negating `Definition 7.4`, discontinuity of $h : D \to ℝ$ at $c \in D$ requires only that there exist some $\epsilon _ {0} \gt 0$ such that for every ${\delta \gt 0}$ there is at least one $x \in D$ with $\vert x - c\vert \le \delta$ and $\vert h(x) - h(c)\vert \gt \epsilon _ {0}$; panel (b) illustrates the special case of a left jump discontinuity ($\lim _ {x \uparrow c} h(x) = L \ne h(c){}$), where choosing $\epsilon \in (0, \vert L - h(c)\vert)$ makes every $x \in [c - \delta, c)$ map outside $[h(c) - \epsilon, h(c) + \epsilon]$ for sufficiently small ${\delta \gt 0}$.

**Note.** Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 272-276, 278-282; manuscript p. 155-156.

---

### Example (7.10 continuous transformations)

**Depends on:** Theorem 7.7

**Statement.**
For example, if $Z _ {n} \xrightarrow[p]{ } c$ as $n \rightarrow \infty$ then

$$
    \begin{gathered}
    Z _ {n}+a \underset{p}{\longrightarrow} c+a \cr
    a Z _ {n} \underset{p}{\longrightarrow} a c \cr
    Z _ {n}^{2} \xrightarrow[p]{ } c^{2}
    \end{gathered}
$$

as the functions $h(u)=u+a, h(u)=a u$, and $h(u)=u^{2}$ are continuous. Also

$$
    \frac{a}{Z _ {n}} \underset{p}{\longrightarrow} \frac{a}{c}
$$

if $c \neq 0$. The condition $c \neq 0$ is important as the function $h(u)=a / u$ is not continuous at $u=0$.

**Note (addendum).** Mathematical completion: For the reciprocal $a / Z _ {n}$ with $c \ne 0$, finite-sample distributions may still satisfy $ℙ[Z _ {n} = 0] \gt 0$ (e.g., $Z _ {n} \sim \mathop{\mathrm{Bernoulli}}\nolimits(1 - 1/n) \xrightarrow{p} 1$); defining $h(u) = a / u$ for $u \ne 0$ and $h(0) = 0$ (matching division by zero in `Mathlib`) produces a Borel-measurable function on $ℝ$ that is continuous at $c \ne 0$ (since $\vert u - c\vert \le \vert c\vert / 2 \implies \vert u\vert \ge \vert c\vert / 2 \gt 0$, and $ℙ[Z _ {n} = 0] \le ℙ[\vert Z _ {n} - c\vert \ge \vert c\vert / 2] \to 0$). When $c = 0$ and $a \ne 0$, $a / Z _ {n}$ fails to converge in probability in general (e.g., $Z _ {n} = (-1)^{n} / n \xrightarrow{p} 0$ gives $a / Z _ {n} = (-1)^{n} n a$).

**Note.** Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 290-306; manuscript p. 156-157.

---

### Example (7.10 mapping a convergent sequence)

**Depends on:** Example (7.10 continuity at a point), Theorem 7.7

**Statement.**
We can again use the graphs of Figure 7.2 to illustrate the point. Supose that $Z _ {n} \xrightarrow[p]{ } c$ is displayed the $x$-axis and $Y _ {n}=h\left(Z _ {n}\right)$ on the $y$-axis. In panel (a) we see that for large $n, Z _ {n}$ is within $\delta$ of the plim $c$. Thus the map $Y _ {n}=h\left(Z _ {n}\right)$ is within $\epsilon$ of $h(c)$. Hence $Y _ {n} \xrightarrow[p]{ } h(c)$. In panel (b), however, this is not the case. While $Z _ {n}$ is within $\delta$ of the plim $c$, the discontinuity at $c$ means that $Y _ {n}$ is not within $\epsilon$ of $h(c)$. Hence $Y _ {n}$ does not converge in probability to $h(c)$.

**Note (addendum).** Mathematical completion: In panel (b), discontinuity of $h$ at $c$ alone does not force $Y _ {n} = h(Z _ {n})$ to fail to converge in probability to $h(c)$: if $h(x) = \mathbb{1}\lbrace x \ge c\rbrace$ (which is right-continuous at $c$ with a left jump as in panel (b)) and $Z _ {n} = c + 1 / n \to c$ (or $Z _ {n} \sim U[c, c + 1/n]$), then $Z _ {n} \xrightarrow{p} c$ and $Y _ {n} = 1 = h(c)$ identically, so $Y _ {n} \xrightarrow{p} h(c)$ still holds. For a left jump discontinuity where $\vert h(x) - h(c)\vert \gt \epsilon _ {0}$ on $[c - \delta _ {0}, c)$, $Y _ {n}$ fails to converge in probability to $h(c)$ if and only if $\limsup _ {n \to \infty} ℙ[Z _ {n} \in [c - \delta, c)] \gt 0$ for small $\delta \in (0, \delta _ {0}]$ (for instance when $Z _ {n} \sim \mathrm{N}(c, 1/n)$, where $ℙ[Z _ {n} \in [c - \delta, c)] \to 1 / 2$).

**Note.** Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 308-308; manuscript p. 157.

---

### Example (7.10 cube of the mean)

**Depends on:** Theorem 7.5, Theorem 7.7

**Statement.**
A convenient property about the CMT is that it does not require that the transformation possess any moments. Suppose that $X$ has a finite mean and variance but does not possess finite moments higher than two. Consider the parameter $\beta=\mu^{3}$ and its estimator $\widehat{\beta}=\bar{X} _ {n}^{3}$. Since $𝔼\vert X\vert^{3}=\infty, 𝔼\vert\widehat{\beta}\vert=\infty$. But since the sample mean $\bar{X} _ {n}$ is consistent, $\bar{X} _ {n} \xrightarrow[p]{ } \mu=𝔼[X]$. By an application of the continuous mapping theorem we obtain $\widehat{\beta} \underset{p}{\longrightarrow} \mu^{3}=\beta$. Thus $\widehat{\beta}$ is consistent even though it does not have a finite mean.

**Note (addendum).** Mathematical completion: Consistency $\widehat{\beta} = \bar{X} _ {n}^{3} \xrightarrow{p} \mu^{3}$ holds under i.i.d. sampling with $𝔼\vert X\vert \lt \infty$ alone by `Theorem 7.5` and `Theorem 7.7` (finite variance is not needed). To prove the asserted non-integrability $𝔼\vert\widehat{\beta}\vert = 𝔼\vert\bar{X} _ {n}\vert^{3} = \infty$ for every $n \ge 1$ when $(X _ {1}, \dots, X _ {n})$ are i.i.d. with $𝔼\vert X _ {1}\vert^{3} = \infty$ (note independence is essential: if $n = 2$ and $X _ {2} = -X _ {1}$, then $\bar{X} _ {2} = 0$ has $𝔼\vert\bar{X} _ {2}\vert^{3} = 0$), let $S _ {n} = \sum _ {i=1}^{n} X _ {i}$ and $S _ {-1} = \sum _ {i=2}^{n} X _ {i}$ (with $S _ {-1} = 0$ for $n = 1$), and choose $M \gt 0$ large enough that $p _ {M} = ℙ[\vert S _ {-1}\vert \le M] \gt 0$. On $\lbrace\vert S _ {-1}\vert \le M\rbrace$, $\vert X _ {1}\vert \le \vert S _ {n}\vert + M$ and convexity of $u \mapsto u^{3}$ on $[0, \infty)$ give $\vert X _ {1}\vert^{3} \le 4\vert S _ {n}\vert^{3} + 4M^{3}$; multiplying by $\mathbb{1}\lbrace\vert S _ {-1}\vert \le M\rbrace$ and using independence of $X _ {1}$ and $S _ {-1}$ yields $p _ {M}𝔼\vert X _ {1}\vert^{3} = 𝔼[\vert X _ {1}\vert^{3}\mathbb{1}\lbrace\vert S _ {-1}\vert \le M\rbrace] \le 4𝔼\vert S _ {n}\vert^{3} + 4M^{3}p _ {M}$, forcing $𝔼\vert S _ {n}\vert^{3} = \infty$ and hence $𝔼\vert\bar{X} _ {n}\vert^{3} = n^{-3}𝔼\vert S _ {n}\vert^{3} = \infty$.

**Note.** Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 314-314; manuscript p. 157.

---

### Example (Section 7.11 continuous functions of moments)

**Depends on:** Theorem 7.8

**Statement.**
1. If $𝔼\vert X\vert\lt\infty, \bar{X} _ {n}^{2} \xrightarrow[p]{ } \mu^{2}$.
2. If $𝔼\vert X\vert\lt\infty, \exp \left(\bar{X} _ {n}\right) \xrightarrow[p]{ } \exp (\mu)$.
3. If $𝔼\vert X\vert\lt\infty, \log \left(\bar{X} _ {n}\right) \xrightarrow[p]{ } \log (\mu)$.
4. If $𝔼\left[X^{2}\right]\lt\infty, \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2}-\bar{X} _ {n}^{2} \xrightarrow[p]{ } 𝔼\left[X^{2}\right]-\mu^{2}=\sigma^{2}$.
5. If $𝔼\left[X^{2}\right]\lt\infty, \widehat{\sigma}=\sqrt{\widehat{\sigma}^{2}} \xrightarrow[p]{ } \sqrt{\sigma^{2}}=\sigma$.
6. If $𝔼\left[X^{2}\right]\lt\infty$ and $𝔼[X] \neq 0, \widehat{\sigma} / \bar{X} _ {n} \xrightarrow[p]{ } \sigma / 𝔼[X]$.
7. If $𝔼\vert X\vert\lt\infty, 𝔼\vert Y\vert\lt\infty$ and $𝔼[Y] \neq 0$, then $\bar{X} _ {n} / \bar{Y} _ {n} \xrightarrow[p]{ } 𝔼[X] / 𝔼[Y]$.

**Note (addendum).** Mathematical completion: Assume $(X _ {i}) _ {i \ge 1}$ are i.i.d. copies of $X$ (and in item 7, $((X _ {i}, Y _ {i})^{\prime}) _ {i \ge 1}$ are i.i.d. in $ℝ^{2}$, or $(X _ {i}) _ {i \ge 1}$ and $(Y _ {i}) _ {i \ge 1}$ are each i.i.d. on a common probability space; companion `hansen_2022_econometrics :: Theorem 6.9`). Item 3 omits the essential condition $\mu = 𝔼[X] \gt 0$: if ${\mu \le 0}$ (e.g., $X \sim \mathrm{N}(0, 1){}$), $\log(\mu)$ is undefined in $ℝ$ (and even when ${\mu \gt 0}$, if $ℙ[\bar{X} _ {n} \le 0] \gt 0$ at finite $n$, $\log$ must be extended measurably to $(-\infty, 0]$, with $ℙ[\bar{X} _ {n} \le 0] \le ℙ[\vert\bar{X} _ {n} - \mu\vert \ge \mu] \to 0$). In item 4, $𝔼[X^{2}] \lt \infty$ implies $𝔼\vert X\vert \lt \infty$, so `Theorem 7.8` applies to $g(x) = (x, x^{2})^{\prime}$ and $h(u _ {1}, u _ {2}) = u _ {2} - u _ {1}^{2}$; in item 5, $\widehat{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} \ge 0$ always lies in $D = [0, \infty)$, where $u \mapsto \sqrt{u}$ is continuous including at the boundary $\sigma^{2} = 0$; and in items 6–7, continuity of $(u _ {1}, u _ {2}) \mapsto u _ {1} / u _ {2}$ at $(\sigma, 𝔼[X])$ and $(𝔼[X], 𝔼[Y])$ holds under $𝔼[X] \ne 0$ and $𝔼[Y] \ne 0$ (defining $u _ {1} / 0 := 0$ on vanishing-probability zero-denominator events).

**Note.** The examples use μ for the population mean and σ² for its variance. Section 7.11 Examples. Source passage: Ch_07/Ch_07.md, lines 318-324; manuscript p. 157.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (7.13 two-point convergence)

**Depends on:** Example (7.3 Example 1 continued), Definition 7.5

**Statement.**
Recall from Section 7.3 the example of a two-point distribution $ℙ\left[Z _ {n}=0\right]=1-p _ {n}$ and $ℙ\left[Z _ {n}=a _ {n}\right]=$ $p _ {n}$. We showed that $Z _ {n}$ converges in probability to zero if either $p _ {n} \rightarrow 0$ or $a _ {n} \rightarrow 0$. This allows, for example, for $a _ {n} \rightarrow \infty$ so long as $p _ {n} \rightarrow 0$. In contrast, in order for $Z _ {n}$ to converge to zero almost surely it is necessary that $a _ {n} \rightarrow 0$.

**Note (addendum).** The passage says that for the two-point sequence to converge to zero almost surely “it is necessary that a_n → 0”. That is not necessary in general: if the probabilities p_n are summable, Z_n is non-zero only finitely often with probability one (Borel-Cantelli), whatever a_n does.

**Note (addendum).** Mathematical completion: Because almost sure convergence depends on the joint law of $(Z _ {n}) _ {n \ge 1}$ on $(\Omega, ℱ, ℙ)$ rather than on marginals alone, the exact criterion depends on the coupling across $n$: under a comonotonic coupling $Z _ {n} = a _ {n}\mathbb{1}\lbrace U \le p _ {n}\rbrace$ with $U \sim U[0, 1]$ and $p _ {n} \to 0$, every $\omega$ with $U(\omega) \gt 0$ satisfies $U(\omega) \gt p _ {n}$ for all sufficiently large $n$, giving $Z _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$ even when $\sum _ {n=1}^{\infty} p _ {n} = \infty$ and $a _ {n} \to \infty$ (e.g., $p _ {n} = 1/n$, $a _ {n} = n$). When $(Z _ {n}) _ {n \ge 1}$ are mutually independent across $n$, the first and second Borel–Cantelli lemmas (Bass (2024, Lemma 21.9); Davidson (1994, Lemma 18.2)) show that $Z _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 0$ holds if and only if $\sum _ {n : \vert a _ {n}\vert \gt \epsilon} p _ {n} \lt \infty$ for every ${\epsilon \gt 0}$.

**Note.** Section 7.13 Almost Sure Convergence and the Strong Law. Source passage: Ch_07/Ch_07.md, lines 427-427; manuscript p. 159.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
