[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Result (4.5 probabilities from the joint density)

**Depends on:** Definition 4.3, Theorem A.20

**Regime.** Bivariate distribution with a joint density. No moment condition.

**Delivers.** Integration of the joint density over a region gives its probability.

**Statement.**
The probability interpretation of a bivariate density is that the probability that the random pair $(X, Y)$ lies in a region in $ℝ^{2}$ equals the area under the density over this region.

This is similar to the property of univariate density functions, but in the bivariate case this requires two-dimensional integration. This means that for any $A \subset ℝ^{2}$

$$
    ℙ[(X, Y) \in A]=\int _ {-\infty}^{\infty} \int _ {-\infty}^{\infty} \mathbb{1}\lbrace(x, y) \in A\rbrace f(x, y) d x d y .
$$

In particular, this implies

$$
    ℙ[a \leq X \leq b, c \leq Y \leq d]=\int _ {c}^{d} \int _ {a}^{b} f(x, y) d x d y .
$$

This is the joint probability that $X$ and $Y$ jointly lie in the intervals $[a, b]$ and $[c, d]$. Take a look at Figure 4.5 which shows this region in the $(x, y)$ plane. The above expression shows that the probability that $(X, Y)$ lie in this region is the integral of the joint density $f(x, y)$ over this region.

**Proof.**
To see this, by the Fundamental Theorem of Calculus (Theorem A.20)

$$
    \int _ {c}^{d} \int _ {a}^{b} f(x, y) d x d y=\int _ {c}^{d} \int _ {a}^{b} \frac{\partial^{2}}{\partial x \partial y} F(x, y) d x d y=ℙ[a \leq X \leq b, c \leq Y \leq d] .
$$

**Note (addendum).** Mathematical completion: Three measure-theoretic steps complete the argument: (1) The region $A$ must be Borel-measurable ($A \in ℬ(ℝ^{2}){}$), not an arbitrary subset of $ℝ^{2}$, so that $\lbrace(X, Y) \in A\rbrace \in ℱ$ and $\mathbb{1} _ {A}$ is Borel-measurable. (2) On rectangles $a \le b, c \le d$, assuming $(X, Y)$ is absolutely continuous with density $f \in L^{1}(ℝ^{2})$ (or $F \in C^{2}(ℝ^{2})$, since mere $\lambda _ {2}$-a.e. differentiability without absolute continuity fails for $Y = X \sim U[0, 1]$), iterated application of `Theorem A.20` and Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)) gives $\int _ {c}^{d}\int _ {a}^{b} f(x, y)\thinspace dx\thinspace dy = F(b, d) - F(b, c) - F(a, d) + F(a, c) = ℙ[a \lt X \le b, c \lt Y \le d]$; equality with $ℙ[a \le X \le b, c \le Y \le d]$ holds because the boundary segments $\lbrace a\rbrace \times [c, d]$ and $[a, b] \times \lbrace c\rbrace$ have $\lambda _ {2}$-measure zero and hence probability zero (Bass (2024, Proposition 13.2)). (3) Defining $Q(A) := \iint _ {ℝ^{2}} \mathbb{1} _ {A}(x, y) f(x, y)\thinspace dx\thinspace dy$ (`Measure.withDensity` in `Mathlib`) for $A \in ℬ(ℝ^{2})$, the Monotone Convergence Theorem (`Theorem A.25`) shows $Q$ is a probability measure on $ℬ(ℝ^{2})$ agreeing with $ℙ _ {X, Y}$ on the algebra of finite disjoint unions of half-open rectangles $\lbrace(a, b] \times (c, d]\rbrace$ generating $ℬ(ℝ^{2})$, so the Monotone Class Theorem (Bass (2024, Theorem 2.10)) / Dynkin's $\pi\text{-}\lambda$ theorem yields $ℙ[(X, Y) \in A] = Q(A)$ for all $A \in ℬ(ℝ^{2})$.

**Note.** The paragraph introducing the probability interpretation gives the calculation on a rectangle. Section 4.5 Probability Density Function. Source passage: Ch_04/Ch_04.md, lines 130-130, 137-149; proof lines 131-135; manuscript p. 80.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L277-L285). Also: [`result_4_5_probabilities_joint_density_Icc`](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L287-L303)
