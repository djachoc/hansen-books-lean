[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.9

**Depends on:** Definition 2.20, Theorem 2.5

**Regime.** Any random variable X with a convex or concave function g, no moment condition stated.

**Delivers.** Jensen’s inequality in the convex and concave directions.

**Statement.**
**Theorem 2.9** **Jensen's Inequality**. For any random variable $X$, if $g(x)$ is a convex function then

$$
    g(𝔼[X]) \leq 𝔼[g(X)] .
$$

If $g(x)$ is a concave function then

$$
    𝔼[g(X)] \leq g(𝔼[X]) .
$$

**Proof.**
We focus on the convex case. Let $a+b x$ be the tangent line to $g(x)$ at $x=𝔼[X]$. Since $g(x)$ is convex, $g(x) \geq a+b x$. Evaluated at $x=X$ and taking expectations we find

$$
    𝔼[g(X)] \geq a+b 𝔼[X]=g(𝔼[X])
$$

as claimed.

**Note (addendum).** Mathematical completion (valid proof via subgradients and strict Jensen equality characterization): (1) *Exact hypotheses*: Let $I \subset ℝ$ be an interval, assume $ℙ[X \in I] = 1$ and $𝔼\vert X\vert \lt \infty$ (which implies $\mu := 𝔼[X] \in I$: clearly $\mu \in \overline{I}$, and if $\mu$ equaled an endpoint $e \notin I$ then $X - e$ would have constant sign on $I$ with $𝔼[X - e] = 0$, forcing $ℙ[X = e] = 1$ by Bass (2024, Proposition 8.1), contradicting $ℙ[X \in I] = 1$). Under Definition 2.23, for convex $g : I \to ℝ$ with $\mu \in \mathop{\mathrm{int}}\nolimits(I)$, a supporting affine lower bound ensures $(g(X))^{-}$ is integrable so $𝔼[g(X)] \in (-\infty, \infty]$ is always well-defined (whereas Mathlib's real-valued `ConvexOn.map_integral_le` additionally assumes $𝔼\vert g(X)\vert \lt \infty$; compare Bass (2024, Proposition 21.6), Davidson (1994, Theorem 9.12), and companion `hansen_2022_econometrics :: Result (Jensen's Inequality B.27)`). (2) *Valid proof of the convex case without differentiability*: The printed proof assumes $g$ has a tangent line at $\mu$, which fails when $g$ is non-differentiable at $\mu$ (e.g., $g(x) = \vert x\vert$ at $\mu = 0$, used in Theorem 2.10!) or when $\mu \in I \setminus \mathop{\mathrm{int}}\nolimits(I)$ is a boundary point where $g' _ {+}(\mu) = -\infty$ (e.g., $g(x) = -x^{1/2}$ on $[0, \infty)$ at $\mu = 0$). If $\mu \in I \setminus \mathop{\mathrm{int}}\nolimits(I)$, $X - \mu$ cannot change sign on $I$, so $𝔼[X - \mu] = 0$ forces $ℙ[X = \mu] = 1$ (`Result (2.16 variance and degeneracy)`) and $g(𝔼[X]) = g(\mu) = 𝔼[g(X)]$ trivially. If $\mu \in \mathop{\mathrm{int}}\nolimits(I)$ (Davidson (1994, Lemma 9.13)), for any $u \lt \mu \lt v$ in $I$, applying Definition 2.20 with $\lambda = (v - \mu)/(v - u) \in (0, 1)$ gives $g(\mu) \le \frac{v-\mu}{v-u}g(u) + \frac{\mu-u}{v-u}g(v)$, which rearranges to $\frac{g(\mu) - g(u)}{\mu - u} \le \frac{g(v) - g(\mu)}{v - \mu}$. Hence $g' _ {-}(\mu) := \sup _ {u \in I, u \lt \mu}\frac{g(\mu)-g(u)}{\mu-u} \le \inf _ {v \in I, v \gt \mu}\frac{g(v)-g(\mu)}{v-\mu} =: g' _ {+}(\mu)$ are finite real numbers; picking any subgradient $b \in [g' _ {-}(\mu), g' _ {+}(\mu)]$ and setting $a := g(\mu) - b\mu$ yields $D(x) := g(x) - (a + bx) = g(x) - g(\mu) - b(x - \mu) \ge 0$ for *all* $x \in I$. Since $ℙ[X \in I] = 1$ and $𝔼\vert a + bX\vert \lt \infty$, monotonicity and linearity of expectation give $𝔼[g(X)] \ge 𝔼[a + bX] = a + b\mu = g(𝔼[X])$. (3) *Concave case and strict equality characterization*: If $g$ is concave on $I$, $-g$ is convex on $I$, so $(-g)(𝔼[X]) \le 𝔼[-g(X)]$ gives $𝔼[g(X)] \le g(𝔼[X])$ in $[-\infty, \infty)$. When $𝔼\vert g(X)\vert \lt \infty$ and $\mu \in \mathop{\mathrm{int}}\nolimits(I)$, $𝔼[g(X)] - g(\mu) = 𝔼[D(X)]$ with $D(X) \ge 0$ $ℙ$-a.s., so by Bass (2024, Proposition 8.1) equality $𝔼[g(X)] = g(𝔼[X])$ holds if and only if $D(X) = 0$ $ℙ$-a.s., i.e., $X$ lies $ℙ$-a.s. in the interval (not necessarily closed: an endpoint of $I$ at which $g$ jumps up is excluded) $L _ {\mu} := \lbrace x \in I : g(x) = g(\mu) + b(x - \mu)\rbrace$ on which $g$ is affine. In particular, if $g$ is *strictly* convex on a neighborhood of $\mu$ (or strictly convex on $I$), the chord inequality is strict so $L _ {\mu} = \lbrace\mu\rbrace$ and $D(x) \gt 0$ for all $x \in I \setminus \lbrace\mu\rbrace$, proving $𝔼[g(X)] = g(𝔼[X])$ holds *if and only if* $ℙ[X = \mu] = 1$ ($X$ is degenerate, Definition 2.16).

**Note.** Section 2.18 Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 852-862; proof lines 864-870; manuscript p. 42.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L125-L132). Also: [`theorem_2_9_convex`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L102-L110), [`theorem_2_9_concave`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L112-L123)
