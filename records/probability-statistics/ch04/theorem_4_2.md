[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.2

**Depends on:** Definition 4.11, Definition 4.3, Definition 4.5, Definition (4.4 joint probability mass function)

**Regime.** Two discrete random variables, or two random variables with a differentiable distribution function. No moment condition.

**Delivers.** Independence criterion by factorization of the joint mass function or density.

**Statement.**
**Theorem 4.2** The discrete random variables $X$ and $Y$ are statistically independent if for all $x$ \& $y$

$$
    \pi(x, y)=\pi _ {X}(x) \pi _ {Y}(y) .
$$

If $X$ and $Y$ have a differentiable distribution function they are statistically independent if for all $x {\char"26} y$

$$
    f(x, y)=f _ {X}(x) f _ {Y}(y) .
$$

**Proof.**
It is more convenient to work with mass functions and densities rather than distributions. In the case of continuous random variables, by differentiating the above expression with respect to $x$ and $y$, we find $f(x, y)=f _ {X}(x) f _ {Y}(y)$. Thus the definition is equivalent to stating that the joint density function factors into the product of the marginal densities.

In the case of discrete random variables a similar argument leads to $\pi(x, y)=\pi _ {X}(x) \pi _ {Y}(y)$, which means that the joint probability mass function factors into the product of the marginal mass functions.

**Note (addendum).** Mathematical completion (iff characterizations via PMF, $\lambda _ {2}$-a.e. PDF, joint CF, and joint MGF): Although the statement writes 'if' (sufficiency), the preceding prose argues only 'only if' (necessity) for smooth CDFs; in fact both criteria are 'if and only if' under exact regularity (cf. Davidson (1994, Theorem 8.20)): (1) *Discrete case*: If $\pi(x, y) = \pi _ {X}(x)\pi _ {Y}(y)$ for all $(x, y) \in ℝ^{2}$, let $𝒳, 𝒴$ be the countable supports of $X, Y$; Tonelli's theorem for nonnegative series (Bass (2024, Example 11.6)) gives $F(x, y) = \sum _ {u \in 𝒳, u \le x}\sum _ {v \in 𝒴, v \le y} \pi _ {X}(u)\pi _ {Y}(v) = \left(\sum _ {u \le x} \pi _ {X}(u)\right)\left(\sum _ {v \le y} \pi _ {Y}(v)\right) = F _ {X}(x)F _ {Y}(y)$, so $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$. Conversely, if $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$, applying `Result (4.3 rectangle probability from the joint distribution)` to $(x - 1/n, x] \times (y - 1/n, y]$ and letting $n \to \infty$ by continuity from above yields $\pi(x, y) = \lim _ {n \to \infty}[F _ {X}(x) - F _ {X}(x - 1/n)][F _ {Y}(y) - F _ {Y}(y - 1/n)] = \pi _ {X}(x)\pi _ {Y}(y)$ for all $(x, y) \in ℝ^{2}$. (2) *Density case*: Assuming $(X, Y)$ admits a joint Lebesgue density $f \in L^{1}(ℝ^{2})$ (not merely a pointwise differentiable CDF), $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$ holds if and only if $f(x, y) = f _ {X}(x)f _ {Y}(y)$ for $\lambda _ {2}$-almost every $(x, y) \in ℝ^{2}$ (modifying a density on a $\lambda _ {2}$-null set preserves independence even if pointwise equality fails there; moreover, $f$ need not be continuous or equal to $f _ {X}f _ {Y}$ pointwise if $f(x, y) = g(x)h(y)$ $\lambda _ {2}$-a.e. for arbitrary nonnegative $g, h \in L^{1}(ℝ)$ with $\iint gh = 1$, where normalization forces $f _ {X}(x) = g(x)\int h$ and $f _ {Y}(y) = h(y)\int g$ $\lambda _ {1}$-a.e.): if $f = f _ {X}f _ {Y}$ $\lambda _ {2}$-a.e., Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)) gives $F(x, y) = \int _ {-\infty}^{x}\int _ {-\infty}^{y} f _ {X}(u)f _ {Y}(v)\thinspace dv\thinspace du = F _ {X}(x)F _ {Y}(y)$ for all $(x, y) \in ℝ^{2}$; conversely, if $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$ and $(X, Y)$ has density $f$, then $F _ {X}, F _ {Y}$ have densities $f _ {X}, f _ {Y}$ (`Definition 4.5`) so $ℙ _ {X, Y} = ℙ _ {X} \otimes ℙ _ {Y}$ has density $f _ {X}(x)f _ {Y}(y)$, forcing $f(x, y) = f _ {X}(x)f _ {Y}(y)$ $\lambda _ {2}$-a.e. by Radon–Nikodym uniqueness (Bass (2024, Theorem 13.4)). (3) *Universal CF and joint-MGF characterizations*: Without *any* discrete, density, or moment assumptions, Kac's theorem (Bass (2024, Proposition 21.45); cf. the uniqueness theorem of Davidson (1994, Theorem 11.12)) establishes that $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$ if and only if their *joint characteristic function* (`Definition 2.22`) factors for all $(s, t) \in ℝ^{2}$: $\varphi _ {X, Y}(s, t) := 𝔼[e^{i(sX + tY)}] = \varphi _ {X}(s)\varphi _ {Y}(t)$; likewise, if the *joint MGF* $M _ {X, Y}(s, t) := 𝔼[e^{s X + t Y}]$ is finite on $(-r, r)^{2}$ for some $r \gt 0$, then $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$ if and only if $M _ {X, Y}(s, t) = M _ {X}(s)M _ {Y}(t)$ for all $(s, t) \in (-r, r)^{2}$.

**Note.** The two paragraphs before the statement differentiate the distribution factorization in the continuous case and cite the corresponding argument for masses. Section 4.11 Independence. Source passage: Ch_04/Ch_04.md, lines 499-509; proof lines 495-497; manuscript p. 89.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L544-L598). Also: [`theorem_4_2_discrete_iff`](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L478-L501), [`theorem_4_2_density_iff`](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L503-L525), [`theorem_4_2`](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L527-L542)
