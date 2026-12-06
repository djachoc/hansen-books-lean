[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.6

**Depends on:** Definition 4.11, Theorem 4.5

**Regime.** Independent variables with moment generating functions.

**Delivers.** Product formula for the moment generating function of the sum.

**Statement.**
**Theorem 4.6** If $X$ and $Y$ are independent with MGFs $M _ {X}(t)$ and $M _ {Y}(t)$, then the MGF of $Z=X+Y$ is $M _ {Z}(t)=M _ {X}(t) M _ {Y}(t)$.

**Proof.**
By the properties of the exponential function $\exp (t(X+Y))=\exp (t X) \exp (t Y)$. By Theorem 4.5, since $X$ and $Y$ are independent

$$
    \begin{aligned}
    M _ {Z}(t) & =𝔼[\exp (t(X+Y))] \cr
    & =𝔼[\exp (t X)) \exp (t Y)] \cr
    & =𝔼[\exp (t X)] 𝔼[\exp (t Y)] \cr
    & =M _ {X}(t) M _ {Y}(t) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (exact MGF domain, CF analogue, and failure of the converse for univariate sum MGFs): (1) *Domain*: Let $𝒟 _ {X} := \lbrace t \in ℝ : M _ {X}(t) = 𝔼[\exp(tX)] \lt \infty\rbrace$ and $𝒟 _ {Y} := \lbrace t \in ℝ : M _ {Y}(t) = 𝔼[\exp(tY)] \lt \infty\rbrace$ (`Definition 2.21`). Because $\exp(tX) \gt 0$ and $\exp(tY) \gt 0$ are Borel transformations of $X$ and $Y$, `Theorem 4.5` applies at every $t \in 𝒟 _ {X} \cap 𝒟 _ {Y}$ to give $M _ {Z}(t) = M _ {X}(t)M _ {Y}(t) \lt \infty$; since $M _ {X}(t) \gt 0$ and $M _ {Y}(t) \gt 0$ for all $t \in ℝ$, Tonelli's theorem (Bass (2024, Theorem 11.3)) applied to $ℙ _ {X} \otimes ℙ _ {Y}$ gives $M _ {Z}(t) = M _ {X}(t)M _ {Y}(t)$ in $[0, \infty]$ for every $t$ and so shows $𝒟 _ {Z} = 𝒟 _ {X} \cap 𝒟 _ {Y}$ (while for characteristic functions $\varphi _ {X}(t) = 𝔼[e^{itX}]$ in `Definition 2.22`, $\vert e^{itX}\vert = 1$ gives $\varphi _ {X+Y}(t) = \varphi _ {X}(t)\varphi _ {Y}(t)$ for *all* $t \in ℝ$ without moment conditions; Bass (2024, Proposition 21.38)). (2) *Converse failure for* $M _ {X+Y}(t) = M _ {X}(t)M _ {Y}(t)$ *vs joint* $M _ {X, Y}(s, t)$: Whereas *two-variable* joint factorization $M _ {X, Y}(s, t) := 𝔼[e^{s X+t Y}] = M _ {X}(s)M _ {Y}(t)$ on $(-r, r)^{2}$ characterizes $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$, *single-variable* sum factorization $M _ {X+Y}(t) = M _ {X}(t)M _ {Y}(t)$ for all $t \in ℝ$ (diagonal $s = t$ only) does *not* imply $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$! Explicit bounded counterexample: let $(X, Y)$ take values in $\lbrace1, 2, 3\rbrace^{2}$ with joint PMF $\pi(i, j) := \frac{1}{9} + \frac{1}{18}\Delta _ {ij}$, where $\Delta := \bigl[\substack{0\cr -1\cr 1}\mkern4mu \substack{1\cr 0\cr -1}\mkern4mu \substack{-1\cr 1\cr 0}\bigr]$ is skew-symmetric with zero row and column sums. Then $\pi(i, j) \in \lbrace\frac{1}{18}, \frac{2}{18}, \frac{3}{18}\rbrace \gt 0$, $\pi _ {X}(i) = \pi _ {Y}(j) = \frac{1}{3}$, and $\sum _ {i+j=k} \Delta _ {ij} = 0$ for every $k \in \lbrace2, \ldots, 6\rbrace$, so $X + Y$ has the *exact* same distribution as the sum of two independent $U\lbrace1, 2, 3\rbrace$ variables—giving $M _ {X+Y}(t) = M _ {X}(t)M _ {Y}(t)$ and $\varphi _ {X+Y}(t) = \varphi _ {X}(t)\varphi _ {Y}(t)$ for *all* $t \in ℝ$—yet $\pi(1, 2) = \frac{1}{6} \ne \frac{1}{9} = \pi _ {X}(1)\pi _ {Y}(2)$, so $X {\mkern5mu\mathrlap{\mkern7mu\text{/}}\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$ (and for CFs without moments, $X = Y \sim \mathop{\mathrm{Cauchy}}\nolimits(0, 1)$ satisfies $\varphi _ {X+Y}(t) = e^{-2\vert t\vert} = \varphi _ {X}(t)\varphi _ {Y}(t)$ for all $t \in ℝ$ by Davidson (1994, Example 11.9)).

**Note.** Section 4.11 Independence. Source passage: Ch_04/Ch_04.md, lines 569-569; proof lines 571-582; manuscript p. 90.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L117-L125). Also: [`theorem_4_6_all_t`](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L127-L133)
