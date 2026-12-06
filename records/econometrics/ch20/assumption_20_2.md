[Econometrics: records](../README.md) / [`ch20`](README.md)

### Assumption 20.2

**Depends on:** Definition (20.1 linear series regression model and projection approximation), Definition 20.1, Definition (20.9 normalized regressor length), Assumption 20.1

**Regime.** uniform conditional square integrability sup_x E[e^2 1{e^2 > B} &#124; X = x] -> 0 as B -> infinity; conditional variance bounded away from zero E[e^2 &#124; X] >= sigma_underline^2 > 0; approximation-length product zeta_K delta_K = o(1) as K -> infinity; inherited: Assumption 20.1

**Statement.**
**Assumption 20.2** In addition to Assumption 20.1

1. $\lim _ {B \rightarrow \infty} \sup _ {x} 𝔼\left[e^{2} \mathbb{1}\left\lbrace e^{2}\gt B\right\rbrace \mid X=x\right]=0$
2. $𝔼\left[e^{2} \mid X\right] \geq \underline{\sigma}^{2}\gt0$
3. $\zeta _ {K} \delta _ {K}=o(1)$ as $K \rightarrow \infty$

**Note (addendum).** Mathematical completion: Part 1 (conditional uniform integrability of $e^{2}$ uniformly in $x \in S$) directly implies uniform boundedness of the conditional variance $\sup _ {x \in S}\sigma^{2}(x) \le \bar{\sigma}^{2} \lt \infty$: pick $B _ {0} \in (0, \infty)$ such that $\sup _ {x \in S}𝔼[e^{2}\mathbb{1}\lbrace e^{2} \gt B _ {0}\rbrace \mid X = x] \le 1$; decomposing $e^{2} = e^{2}\mathbb{1}\lbrace e^{2} \le B _ {0}\rbrace + e^{2}\mathbb{1}\lbrace e^{2} \gt B _ {0}\rbrace$ gives $\sigma^{2}(x) = 𝔼[e^{2} \mid X = x] \le B _ {0} + 1 =: \bar{\sigma}^{2} \lt \infty$ for all $x \in S$. Conversely, Part 1 holds automatically whenever $e$ is independent of $X$ with $𝔼[e^{2}] \lt \infty$, or whenever a uniform conditional $(2 + \delta)$-moment bound $\sup _ {x \in S}𝔼[\vert e\vert^{2+\delta} \mid X = x] \le C \lt \infty$ (${\delta \gt 0}$) holds (Newey (1997, Assumption 3); it is implied, with $\delta = 2$, by the bounded conditional fourth moment of Li and Racine (2007, Assumption 15.5(i))), since Markov's inequality yields $𝔼[e^{2}\mathbb{1}\lbrace e^{2} \gt B\rbrace \mid X = x] \le B^{-\delta/2}𝔼[\vert e\vert^{2+\delta} \mid X = x] \le CB^{-\delta/2} \to 0$ as $B \to \infty$. Part 2 ($\inf _ {x \in S}\sigma^{2}(x) \ge \underline{\sigma}^{2} \gt 0$) prevents degenerate variance collapse along localized sequences $a _ {K}$: if $\sigma^{2}(x _ {0}) = 0$, then for $a(m) = m(x _ {0})$ a localized B-spline basis has $V _ {K}(x _ {0})/\zeta _ {K}(x _ {0})^{2} \to 0$, violating nondegeneracy in (20.47).

**Note.** Commentary notes that part 1 implies bounded conditional variance $𝔼[e^2 \mid X] \leq \bar{\sigma}^2 \lt \infty$, and part 3 holds on compact support with positive density when $m^{\prime\prime}(x)$ is uniformly continuous for polynomials or $m^{\prime}(x)$ is uniformly continuous for splines. Section 20.13 Asymptotic Normality. Source passage: Ch_20/Ch_20.md, lines 533-537; manuscript p. 722.

**Note (references).** (1) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (2) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesProjections.lean#L93-L101)
