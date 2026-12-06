[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.26

**Depends on:** Definition A.1, Definition A.17, Definition A.19

**Regime.** deterministic; sequence f_n(x) converging pointwise to f(x) with &#124;f_n(x)&#124; <= g(x) for an integrable function g(x)

**Delivers.** integrability of f(x) and convergence int f_n(x) dx -> int f(x) dx as n -> infinity

**Statement.**
**Theorem A.26** **Dominated Convergence Theorem**. If $f _ {n}(x)$ is a sequence of functions which converges pointwise to $f(x)$ and $\left\vert f _ {n}(x)\right\vert \leq g(x)$ where $g(x)$ is integrable, then $f(x)$ is integrable and $\int f _ {n}(x) d x \rightarrow \int f(x) d x$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.26): On a measure space $(𝒳, ℱ, \mu)$, assume each $f _ {n} : 𝒳 \to ℝ$ is $(ℱ, ℬ(ℝ))$-measurable, $g \in ℒ^{1}(\mu)$ (`Definition A.19`, nonnegative measurable with $\int _ {𝒳} g\thinspace d\mu \lt \infty$), $\vert f _ {n}\vert \le g$ $\mu$-a.e. for all $n \ge 1$, and $f _ {n} \to f$ $\mu$-a.e. (`MeasureTheory.tendsto_integral_of_dominated_convergence` in `Mathlib`; Bass (2024, Theorem 7.9) and Davidson (1994, Theorem 4.12)). Integrable domination cannot be omitted: both the escaping bump $f _ {n} = \mathbb{1} _ {[n, n+1]}$ on $ℝ$ and the concentration spike $f _ {n} = n\mathbb{1} _ {(0, 1/n)}$ on $(0, 1)$ (Bass (2024, Example 7.3)) satisfy $f _ {n}(x) \to 0$ pointwise everywhere while $\int f _ {n}(x)\thinspace dx = 1 \not\to 0$. *Proof* via `Theorem A.24` (Bass (2024, Theorem 7.8)): modifying $(f _ {n}), f, g$ on a combined $\mu$-null set so $\vert f _ {n}(x)\vert \le g(x)$ and $f _ {n}(x) \to f(x)$ hold everywhere preserves measurability of $f$ and all integrals; taking limits in $\vert f _ {n}(x)\vert \le g(x)$ gives $\vert f(x)\vert \le g(x)$, so $f \in ℒ^{1}(\mu)$ with $\int \vert f\vert\thinspace d\mu \le \int g\thinspace d\mu \lt \infty$. Moreover, $h _ {n} := 2g - \vert f _ {n} - f\vert \ge 0$ is measurable and satisfies $\liminf _ {n \to \infty} h _ {n} = 2g$; applying `Theorem A.24` and `Theorem A.17` gives $\int 2g\thinspace d\mu \le \liminf _ {n \to \infty} \int (2g - \vert f _ {n} - f\vert)\thinspace d\mu = \int 2g\thinspace d\mu - \limsup _ {n \to \infty} \int \vert f _ {n} - f\vert\thinspace d\mu$. Subtracting the finite number $\int 2g\thinspace d\mu \in [0, \infty)$ forces $\limsup _ {n \to \infty} \int \vert f _ {n} - f\vert\thinspace d\mu \le 0$, so $\lim _ {n \to \infty} \int \vert f _ {n} - f\vert\thinspace d\mu = 0$ and $\vert\int f _ {n}\thinspace d\mu - \int f\thinspace d\mu\vert \le \int \vert f _ {n} - f\vert\thinspace d\mu \to 0$ (Bass (2024, Proposition 7.7)).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 302-302; manuscript p. 378.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L354-L371)
