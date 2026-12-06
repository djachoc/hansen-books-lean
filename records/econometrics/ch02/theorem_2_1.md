[Econometrics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.1

**Depends on:** Definition (2.5 conditional expectation function), Definition (2.6 conditional density), Definition (2.6 conditional expectation from a density)

**Regime.** Population expectation, integrable Y and any random vector X. The proof assumes a joint density.

**Delivers.** Unconditional expectation from averaging the conditional expectation.

**Statement.**
**Theorem 2.1 Simple Law of Iterated Expectations**
If $𝔼\vert Y\vert\lt\infty$ then for any random vector $X$,

$$
    𝔼[𝔼[Y \mid X]]=𝔼[Y] .
$$

**Referenced equations:**

$$
    m(x)=𝔼[Y \mid X=x]=\int _ {-\infty}^{\infty} y f _ {Y \mid X}(y \mid x) d y. \qquad (2.6)
$$

**Proof.**
For convenience, assume that the variables have a joint density $f(y, x)$. Since $𝔼[Y \mid X]$ is a function of the random vector $X$ only, to calculate its expectation we integrate with respect to the density $f _ {X}(x)$ of $X$, that is

$$
    𝔼[𝔼[Y \mid X]]=\int _ {ℝ^{k}} 𝔼[Y \mid X] f _ {X}(x) d x.
$$

Substituting in (2.6) and noting that $f _ {Y \mid X}(y \mid x) f _ {X}(x)=f(y, x)$, we find that the above expression equals

$$
    \int _ {ℝ^{k}}\left(\int _ {ℝ} y f _ {Y \mid X}(y \mid x) d y\right) f _ {X}(x) d x=\int _ {ℝ^{k}} \int _ {ℝ} y f(y, x) d y d x=𝔼[Y]
$$

the unconditional expectation of $Y$.

**Note (addendum).** Mathematical completion (general measure-theoretic proof and Fubini completion of printed density proof): On $(\Omega, ℱ, ℙ)$, assume $Y \in L^{1}(\Omega, ℱ, ℙ)$ ($𝔼\vert Y\vert \lt \infty$) and $X : (\Omega, ℱ) \to (ℝ^{k}, ℬ(ℝ^{k}))$ is any measurable random vector (or $𝒢 \subseteq ℱ$ any $\text{sub-}\sigma$-algebra; `MeasureTheory.integral_condExp` in `Mathlib`, `hansen_2022_probabilitystatistics :: Theorem 4.13`, and Davidson (1994, Theorem 10.8)). Note that $𝔼\vert Y\vert \lt \infty$ is essential: if $X \sim \mathrm{Cauchy}(0, 1)$ and $Y = X$, then $𝔼[Y \mid X = x] = x$ is finite for every $x \in ℝ$, yet neither $𝔼[Y]$ nor $𝔼[𝔼[Y \mid X]]$ exists ($𝔼\vert X\vert = \infty$). (1) *General measure-theoretic proof* (covering discrete, continuous, mixed, and singular laws without assuming a joint density): By `Theorem 2.13` (Ash (1972, Theorem 6.3.3)), $m(X) = 𝔼[Y \mid X]$ is $\sigma(X)$-measurable and satisfies $𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace Y] = 𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace m(X)]$ for every $𝒳 \in ℬ(ℝ^{k})$. Evaluating first at $𝒳 _ {+} = \lbrace x \in ℝ^{k} : m(x) \ge 0\rbrace$ and $𝒳 _ {-} = \lbrace x \in ℝ^{k} : m(x) \lt 0\rbrace$ proves $m(X) \in L^{1}(ℙ)$ via $𝔼\vert m(X)\vert = 𝔼[\mathbb{1}\lbrace X \in 𝒳 _ {+}\rbrace Y] - 𝔼[\mathbb{1}\lbrace X \in 𝒳 _ {-}\rbrace Y] \le 𝔼\vert Y\vert \lt \infty$; evaluating at $𝒳 = ℝ^{k}$ ($\mathbb{1}\lbrace X \in ℝ^{k}\rbrace \equiv 1$) then yields $𝔼[𝔼[Y \mid X]] = 𝔼[m(X)] = 𝔼[Y]$. (2) *Completion of printed density proof*: Restrict the outer integral to $S _ {X}^{\circ} = \lbrace x \in ℝ^{k} : 0 \lt f _ {X}(x) \lt \infty \text{ and } \int _ {ℝ} \vert y\vert f(y, x)\thinspace dy \lt \infty\rbrace$ (since $\int _ {ℝ^{k} \setminus S _ {X}^{\circ}} f _ {X}(x)\thinspace dx = 0$); under $𝔼\vert Y\vert = \int _ {ℝ^{k}}\int _ {ℝ} \vert y\vert f(y, x)\thinspace dy\thinspace dx \lt \infty$, Tonelli's and Fubini's theorems (`hansen_2022_probabilitystatistics :: Theorem A.23`) justify $\int _ {S _ {X}^{\circ}}\bigl(\int _ {ℝ} y\frac{f(y, x)}{f _ {X}(x)}\thinspace dy\bigr)f _ {X}(x)\thinspace dx = \int _ {ℝ^{k}}\int _ {ℝ} yf(y, x)\thinspace dy\thinspace dx = 𝔼[Y]$.

**Note.** Section 2.7 Law of Iterated Expectations. Source passage: Ch_02/Ch_02.md, lines 305-310; proof lines 1901-1913; manuscript p. 21.

**Note (references).** (1) Ash, Robert B. (1972): *Real Analysis and Probability*, Academic Press. · [DOI 10.1016/C2013-0-06164-6](https://doi.org/10.1016/C2013-0-06164-6) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L140-L148)
