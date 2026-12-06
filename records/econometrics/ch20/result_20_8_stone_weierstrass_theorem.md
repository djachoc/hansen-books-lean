[Econometrics: records](../README.md) / [`ch20`](README.md)

### Result (20.8 Stone-Weierstrass Theorem)

**Depends on:** Definition (20.2 polynomial regression model)

**Regime.** deterministic; m(x) continuous on compact set S, polynomial basis X_K(x)

**Delivers.** uniform polynomial approximation on S to arbitrary accuracy epsilon > 0 for sufficiently large K

**Statement.**
An elegant and famous theorem is the **Stone-Weierstrass Theorem** (Weierstrass, 1885, Stone, 1948) which states that any continuous function can be uniformly well approximated by a polynomial of sufficiently high order. Specifically, the theorem states that if $m(x)$ is continuous on a compact set $S$ then for any ${\epsilon\gt0}$ there is some $K$ sufficiently large such that

$$
    \inf _ {\beta} \sup _ {x \in S}\left\vert m(x)-X _ {K}(x)^{\prime} \beta\right\vert \leq \epsilon . \qquad (20.7)
$$

Thus the true unknown $m(x)$ can be arbitrarily well approximated by selecting a suitable polynomial.

**Proof.** Not proved in source. Stated with attribution to Weierstrass (1885) and Stone (1948).

**Note (addendum).** Mathematical completion (omitted proof of Weierstrass approximation): The statement implicitly requires $S \subset ℝ$ to be compact (closed and bounded) and $X _ {K}(x) = (1, x, \dots, x^{K-1})^{\prime}$ to be the univariate polynomial basis (for compact $S \subset ℝ^{d}$ with $d \ge 2$, univariate powers of one coordinate fail to separate points, so one must replace $X _ {K}$ by the multivariate polynomial algebra of `Definition (20.24 multivariate tensor-product series model)` as in Stone (1948)); compactness of $S$ is indispensable because $m(x) = e^{x}$ on non-compact $S = ℝ$ satisfies $\sup _ {x \in ℝ}\vert e^{x} - X _ {K}(x)^{\prime}\beta\vert = +\infty$ for every $K \ge 1$ and $\beta \in ℝ^{K}$. To prove the result on nonempty compact $S \subset ℝ$, if $S = \lbrace x _ {0}\rbrace$ is a singleton take $K = 1$ and $\beta _ {0} = m(x _ {0})$; otherwise let $a := \min S \lt b := \max S$, extend $m \in C(S)$ to $\bar{m} \in C([a, b])$ via the Tietze Extension Theorem (Bass (2024, Theorem 20.35)), and rescale to $g(u) := \bar{m}(a + u(b - a)) \in C([0, 1])$. By compactness of $[0, 1]$, $\vert g(u)\vert \le M \lt \infty$ and $g$ is uniformly continuous: given ${\epsilon \gt 0}$, choose ${\delta \gt 0}$ such that $\vert u - v\vert \lt \delta \implies \vert g(u) - g(v)\vert \le \epsilon/2$. For degree $p = K - 1 \ge 1$, form the Bernstein polynomial $B _ {p}(u) := \sum _ {j=0}^{p} g(j/p)\binom{p}{j}u^{j}(1 - u)^{p-j} = 𝔼[g(S _ {p}/p)]$ where $S _ {p} \sim \mathop{\mathrm{Binomial}}\nolimits(p, u)$ has $𝔼[S _ {p}/p] = u$ and $\mathop{\mathrm{var}}\nolimits(S _ {p}/p) = u(1 - u)/p \le 1/(4p)$. Splitting on $\lbrace\vert S _ {p}/p - u\vert \lt \delta\rbrace$ and using Chebyshev's inequality (`hansen_2022_probabilitystatistics :: Theorem 7.1`) gives $\vert B _ {p}(u) - g(u)\vert \le 𝔼\vert g(S _ {p}/p) - g(u)\vert \le \epsilon/2 + 2Mℙ[\vert S _ {p}/p - u\vert \ge \delta] \le \epsilon/2 + 2M\delta^{-2}/(4p) \le \epsilon$ uniformly in $u \in [0, 1]$ for all $p \ge M/(\epsilon\delta^{2})$; setting $P _ {K}(x) := B _ {K-1}(\frac{x - a}{b - a}) = X _ {K}(x)^{\prime}\beta$ yields $\sup _ {x \in S}\vert m(x) - X _ {K}(x)^{\prime}\beta\vert \le \sup _ {u \in [0, 1]}\vert g(u) - B _ {K-1}(u)\vert \le \epsilon$ (Weierstrass (1885); Lorentz (1986, Theorem 1.1.1)).

**Note.** Section 20.8 Stone-Weierstrass and Jackson Approximation Theory. Source passage: Ch_20/Ch_20.md, lines 284-290; manuscript p. 715.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Lorentz, George G. (1986): *Approximation of Functions*, Second Edition, Chelsea. · [ISBN 0-8284-0322-8](https://openlibrary.org/books/OL2558418M/Approximation_of_functions) (4) Stone, Marshall H. (1948): “The generalized Weierstrass approximation theorem,” *Mathematics Magazine*, 21, 167-184. · [DOI 10.2307/3029750](https://doi.org/10.2307/3029750) (5) Weierstrass, Karl (1885): “Über die analytische Darstellbarkeit sogenannter willkürlicher Functionen einer reellen Veränderlichen,” *Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften zu Berlin*.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesProjections.lean#L16-L38)
