[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.3

**Depends on:** Definition 4.9, Theorem 4.2

**Regime.** Independent continuously distributed random variables. No moment condition.

**Delivers.** Each conditional density equals its marginal density.

**Statement.**
**Theorem 4.3** If $X$ and $Y$ are independent and continuously distributed,

$$
    \begin{aligned}
    & f _ {Y \mid X}(y \mid x)=f _ {Y}(y) \cr
    & f _ {X \mid Y}(x \mid y)=f _ {X}(x) .
    \end{aligned}
$$

**Proof.**
Thus the conditional density equals the marginal (unconditional) density. This means that $X=x$ does not affect the shape of the density of $Y$. This seems reasonable given that the two random variables are independent. To see this

$$
    f _ {Y \mid X}(y \mid x)=\frac{f(x, y)}{f _ {X}(x)}=\frac{f _ {X}(x) f _ {Y}(y)}{f _ {X}(x)}=f _ {Y}(y) .
$$

**Note (addendum).** Mathematical completion: Assumes $(X, Y)$ admits a joint Lebesgue density $f \in L^{1}(ℝ^{2})$ (equivalently, under $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$, $X$ and $Y$ admit marginal densities $f _ {X}$ and $f _ {Y}$). By `Definition 4.9`, the first identity holds on $S _ {X} = \lbrace x \in ℝ : 0 \lt f _ {X}(x) \lt \infty\rbrace$ and the second (proved symmetrically via $f _ {X \mid Y}(x \mid y) = \frac{f(x, y)}{f _ {Y}(y)} = \frac{f _ {X}(x)f _ {Y}(y)}{f _ {Y}(y)} = f _ {X}(x){}$) holds on $S _ {Y} = \lbrace y \in ℝ : 0 \lt f _ {Y}(y) \lt \infty\rbrace$. For an arbitrary joint-density representative $f$ (where $f(x, y) = f _ {X}(x)f _ {Y}(y)$ holds $\lambda _ {2}$-a.e. by `Theorem 4.2`), Fubini's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)) implies that for $ℙ _ {X}$-almost every $x \in S _ {X}$, $f _ {Y \mid X}(y \mid x) = f _ {Y}(y)$ for $\lambda _ {1}$-almost every $y \in ℝ$ (and everywhere on $S _ {X} \times ℝ$ when using the canonical product version $f(x, y) = f _ {X}(x)f _ {Y}(y){}$).

**Note.** The next paragraph and display substitute the factored joint density into the conditional density of Y given X. Section 4.11 Independence. Source passage: Ch_04/Ch_04.md, lines 513-520; proof lines 522-526; manuscript p. 89.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L617-L712). Also: [`theorem_4_3_product`](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L600-L615)
