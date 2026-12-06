[Econometrics: records](../README.md) / [`ch22`](README.md)

### Theorem 22.3

**Depends on:** Definition (22.1 m-estimator and criterion function), Definition (22.3 population criterion and identification), Theorem 22.1, Theorem 22.2

**Regime.** i.i.d. $(Y _ i, X _ i)$; $\rho(Y, X, \theta)$ almost surely continuous on compact $\Theta$; integrable envelope $\vert\rho(Y, X, \theta)\vert \le G(Y, X)$ with $𝔼[G(Y, X)] \lt \infty$; unique minimizer $\theta _ 0$ of $S(\theta)$.

**Delivers.** Consistency $\widehat{\theta} \xrightarrow{p} \theta _ 0$ of the m-estimator under primitive conditions.

**Statement.**
**Theorem 22.3** $\widehat{\theta} \xrightarrow[p]{ } \theta _ {0}$ as $n \rightarrow \infty$ if

1. $\left(Y _ {i}, X _ {i}\right)$ are i.i.d.
2. $\rho(Y, X, \theta)$ is continuous in $\theta \in \Theta$ with probability one.
3. $\vert\rho(Y, X, \theta)\vert \leq G(Y, X)$ where $𝔼[G(Y, X)]\lt\infty$.
4. $\Theta$ is compact.
5. $\theta _ {0}$ uniquely minimizes $S(\theta)$.

**Proof.**
Combining Theorems 22.1 and 22.2 we obtain a set of conditions for consistent estimation.

**Note (addendum).** Mathematical completion: Combining `Theorem 22.1` and `Theorem 22.2` requires verifying that pointwise uniqueness of $\theta _ {0}$ on compact $\Theta$ (Condition 5: $S(\theta) \gt S(\theta _ {0})$ for all $\theta \in \Theta \setminus \lbrace\theta _ {0}\rbrace$) implies the well-separated uniqueness Condition 2 of `Theorem 22.1` (a measurable exact sample minimizer $\widehat{\theta} \in \Theta$ exists by the Measurable Maximum Theorem only when this theorem's Condition 2 means that $\theta \mapsto \rho(Y, X, \theta)$ is a.s. continuous on all of $\Theta$; under the book's $\text{per-}\theta$ reading on p. 764, that discontinuities occur at points of zero probability, an exact minimizer need not exist, e.g. $Y \sim \mathrm{U}[0, 1]$, $\Theta = [0, 1]$ and $\rho = (\theta - 1/2)^{2} + \theta - \mathbb{1}\lbrace Y \lt \theta\rbrace$, where $S _ {n}$ drops by ${1}/n$ just to the right of each $Y _ {i}$ and $\inf _ {\Theta}S _ {n}$ is not attained, so the result is read for any measurable near-minimizer with $S _ {n}(\widehat{\theta}) \le \inf _ {\Theta}S _ {n} + o _ {p}(1)$, which implies the condition $S _ {n}(\widehat{\theta}) \le S _ {n}(\theta _ {0}) + o _ {p}(1)$ of the `Theorem 22.1` remark). Under Conditions 2 and 3, if $\theta _ {m} \to \theta$ in $\Theta$, then $\rho(Y, X, \theta _ {m}) \to \rho(Y, X, \theta)$ a.s. and $\vert\rho(Y, X, \theta _ {m})\vert \le G(Y, X) \in L^{1}$, so the Dominated Convergence Theorem implies $S : \Theta \to ℝ$ is continuous on $\Theta$. Fix ${\epsilon \gt 0}$; because $\Theta$ is compact (Condition 4), the closed subset $K _ {\epsilon} := \lbrace\theta \in \Theta : \Vert\theta - \theta _ {0}\Vert \ge \epsilon\rbrace$ is compact. If $K _ {\epsilon} = \emptyset$, Condition 2 of `Theorem 22.1` holds vacuously; if $K _ {\epsilon} \ne \emptyset$, continuity of $S$ on compact $K _ {\epsilon}$ implies $S$ attains its infimum at some $\theta _ {\epsilon}^{\ast} \in K _ {\epsilon}$, and $\theta _ {\epsilon}^{\ast} \ne \theta _ {0}$ together with Condition 5 gives $\inf _ {\theta \in K _ {\epsilon}} S(\theta) = S(\theta _ {\epsilon}^{\ast}) \gt S(\theta _ {0})$. Since `Theorem 22.2` delivers uniform convergence $\sup _ {\theta \in \Theta}\vert S _ {n}(\theta) - S(\theta)\vert \xrightarrow{p} 0$, `Theorem 22.1` yields $\widehat{\theta} \xrightarrow{p} \theta _ {0}$.

**Note.** The argument is the sentence immediately preceding the statement, which combines Theorem 22.1 and Theorem 22.2. Section 22.5 Uniform Law of Large Numbers. Source passage: Ch_22/Ch_22.md, lines 136-142; proof lines 134-134; manuscript p. 765.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch22/MEstimators.lean#L130-L170)
