[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Result (2.12 density of a squared variable)

**Depends on:** Definition 2.7, Definition 2.9

**Regime.** X has a density on the real line and Y is its square. The CDF is given for nonnegative y. No moment condition.

**Delivers.** Density of the square of a continuous random variable.

**Statement.**
If $Y=g(X)$ where $g(x)$ is not monotonic, we can (in some cases) derive the distribution of $Y$ by direct manipulations. We illustrate by focusing on the case where $g(x)=x^{2}$, $𝒳=ℝ$, and $X$ has density $f _ {X}(x)$.

$Y$ has support $𝒴 \subset[0, \infty)$. For $y \geq 0$,

$$
    \begin{aligned}
    f _ {Y}(y) & =\frac{f _ {X}(\sqrt{y})}{2 \sqrt{y}}+\frac{f _ {X}(-\sqrt{y})}{2 \sqrt{y}} \cr
    & =\frac{f _ {X}(\sqrt{y})+f _ {X}(-\sqrt{y})}{2 \sqrt{y}} .
    \end{aligned}
$$

**Proof.**

$$
    \begin{aligned}
    F _ {Y}(y) & =ℙ[Y \leq y] \cr
    & =ℙ\left[X^{2} \leq y\right] \cr
    & =ℙ[\vert X\vert \leq \sqrt{y}] \cr
    & =ℙ[-\sqrt{y} \leq X \leq \sqrt{y}] \cr
    & =ℙ[X \leq \sqrt{y}]-ℙ[X\lt-\sqrt{y}] \cr
    & =F _ {X}(\sqrt{y})-F _ {X}(-\sqrt{y}) .
    \end{aligned}
$$

We find the density by taking the derivative and applying the chain rule.

**Note (addendum).** Mathematical completion (domain at $y = 0$, $L^{1}$ justification, and general $\text{piecewise-}C^{1}$ Jacobian formula): (1) The displayed density formula divides by $2\sqrt{y}$, so it holds strictly for $y \gt 0$ (not $y = 0$ as printed in 'For $y \ge 0$'), with $f _ {Y}(y) = 0$ for $y \le 0$; since ${\lbrace0\rbrace}$ has Lebesgue measure zero and $ℙ[Y = 0] = ℙ[X = 0] = 0$, setting $f _ {Y}(0) = 0$ (or arbitrary) yields a valid PDF on $ℝ$. (2) In the proof, $ℙ[X \lt -\sqrt{y}] = F _ {X}(-\sqrt{y})$ uses continuity of $F _ {X}$ (`Result (2.8 point probabilities for continuous variables)`), and pointwise chain-rule differentiation at $y \gt 0$ holds whenever $f _ {X}$ is continuous at $\pm\sqrt{y}$ (or $\lambda$-a.e. for general $f _ {X} \in L^{1}(ℝ)$, since substituting $x = \sqrt{u}$ on $(0, \sqrt{y})$ and $x = -\sqrt{u}$ on $(-\sqrt{y}, 0)$ directly gives $F _ {Y}(y) = \int _ {-\sqrt{y}}^{\sqrt{y}}f _ {X}(x)\thinspace dx = \int _ {0}^{y}\frac{f _ {X}(\sqrt{u}) + f _ {X}(-\sqrt{u})}{2\sqrt{u}}\thinspace du$ for all $y \ge 0$). (3) *General piecewise-*$C^{1}$ *change-of-variables formula*: if $ℝ \setminus N$ ($\lambda(N) = 0$, so $ℙ[X \in N] = 0$) partitions into at most countably many pairwise disjoint open intervals $\lbrace I _ {k}\rbrace _ {k \in K}$ on each of which $g\vert _ {I _ {k}} : I _ {k} \to J _ {k} := g(I _ {k})$ is strictly monotone with $C^{1}$ inverse $h _ {k} : J _ {k} \to I _ {k}$, then for every Borel set $B \in ℬ(ℝ)$, countable additivity, Theorem 2.4 (Davidson (1994, Theorem 8.12)) on each branch, and the monotone convergence theorem applied to the partial sums of non-negative functions (Theorem A.25; Bass (2024, Theorem 7.1)) give $ℙ[g(X) \in B] = \sum _ {k \in K}\int _ {g^{-1}(B) \cap I _ {k}}f _ {X}(x)\thinspace dx = \sum _ {k \in K}\int _ {B \cap J _ {k}}f _ {X}(h _ {k}(y))\vert h' _ {k}(y)\vert\thinspace dy = \int _ {B}\left(\sum _ {k \in K}f _ {X}(h _ {k}(y))\vert h' _ {k}(y)\vert\mathbb{1} _ {J _ {k}}(y)\right)dy$, proving $f _ {Y}(y) = \sum _ {k : y \in J _ {k}}f _ {X}(h _ {k}(y))\vert h' _ {k}(y)\vert$ $\lambda$-a.e.

**Note.** Hansen expresses the CDF of the square as an interval probability and applies the chain rule in the next display. Section 2.12 Non-Monotonic Transformations. Source passage: Ch_02/Ch_02.md, lines 530-532, 547-552; proof lines 534-545; manuscript p. 36.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L378-L473)
