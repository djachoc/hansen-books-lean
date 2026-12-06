[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.4

**Depends on:** Definition 2.7, Definition 2.9, Definition 2.10, Definition (2.11 Jacobian)

**Regime.** X has a continuous density on its support, g is strictly monotone, and its inverse is continuously differentiable on the transformed support. No moment condition.

**Delivers.** Density of a monotone transformation using the absolute derivative of its inverse.

**Statement.**
**Theorem 2.4** If $X \sim f _ {X}, f _ {X}(x)$ is continuous on $𝒳, g(x)$ is strictly monotone, and $g^{-1}(y)$ is continuously differentiable on $𝒴$, then for $y \in 𝒴$

$$
    f _ {Y}(y)=f _ {X}\left(g^{-1}(y)\right) J(y)
$$

where $J(y)=\left\vert\frac{d}{d y} g^{-1}(y)\right\vert$.

**Proof.**
The probability distribution of $Y$ is $F _ {Y}(y)=ℙ[Y \leq y]=ℙ[g(X) \leq y]$. Let $B(y)$ be the set of $x \in ℝ$ such that $g(x) \leq y$. The events $\lbrace g(X) \leq y\rbrace$ and $\lbrace X \in B(y)\rbrace$ are identical. So the distribution function for $Y$ is

$$
    F _ {Y}(y)=ℙ[X \in B(y)] .
$$

This shows that the distribution of $Y$ is determined by the probability function of $X$.

When $g(x)$ is strictly monotonically increasing then $g(x)$ has an inverse function

$$
    h(y)=g^{-1}(y)
$$

which implies $X=h(Y)$ and $B(y)=(-\infty, h(y)]$. The distribution function of $Y$ is

$$
    F _ {Y}(y)=ℙ[X \leq h(y)]=F _ {X}(h(y)) .
$$

The density function is its derivative. By the chain rule we find

$$
    f _ {Y}(y)=\frac{d}{d y} F _ {X}(h(y))=f _ {X}(h(y)) \frac{d}{d y} h(y)=f _ {X}(h(y))\left\vert\frac{d}{d y} h(y)\right\vert .
$$

The last equality holds since $h(y)$ has a positive derivative.

Now suppose that $g(x)$ is monotonically decreasing with inverse function $h(y)$. Then $B(y)=[h(y), \infty)$ so

$$
    F _ {Y}(y)=ℙ[X \geq h(y)]=1-F _ {X}(h(y)) .
$$

The density function is the derivative

$$
    f _ {Y}(y)=-\frac{d}{d y} F _ {X}(h(y))=-f _ {X}(h(y)) \frac{d}{d y} h(y)=f _ {X}(h(y))\left\vert\frac{d}{d y} h(y)\right\vert .
$$

The last equality holds since $h(y)$ has a negative derivative.

**Note (addendum).** Mathematical completion: To make two-sided differentiability and global normalization completely rigorous (compare Davidson (1994, Theorem 8.12)): (1) Assume $𝒳 = (a, b) \subset ℝ$ ($-\infty \le a \lt b \le \infty$) is an *open* interval with $ℙ[X \in 𝒳] = 1$ (dropping any closed endpoints of Lebesgue measure zero), $g : 𝒳 \to 𝒴 := g(𝒳)$ is a strictly monotone bijection onto the open interval $𝒴$ whose inverse $h = g^{-1} : 𝒴 \to 𝒳$ is continuously differentiable on $𝒴$, and set $f _ {Y}(y) = 0$ outside $𝒴$. (2) In the proof, restricting events to $\lbrace X \in 𝒳\rbrace$ (since $ℙ[X \notin 𝒳] = 0$) gives $F _ {Y}(y) = F _ {X}(h(y))$ for $y \in 𝒴$ when $g$ is strictly increasing and $F _ {Y}(y) = ℙ[X \ge h(y)] = 1 - F _ {X}(h(y))$ when $g$ is strictly decreasing (using $ℙ[X = h(y)] = 0$ from `Result (2.8 point probabilities for continuous variables)` since $F _ {X}$ is continuous); continuity of $f _ {X}$ on the open interval $𝒳$ ensures via Theorem A.19 that $F _ {X}$ is classically differentiable at $h(y) \in 𝒳$ with $F' _ {X}(h(y)) = f _ {X}(h(y))$, justifying the chain rule (Theorem A.9). (3) More generally, in Lebesgue measure theory (`MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul` in Mathlib), continuity of $f _ {X}$ is unnecessary: for *any* Borel density $f _ {X} \in L^{1}(ℝ)$ vanishing outside $𝒳$ and strictly monotone $g$ with locally absolutely continuous inverse $h : 𝒴 \to 𝒳$ (in particular $h \in C^{1}(𝒴){}$), changing variables $x = h(u)$ directly yields $F _ {Y}(y) = \int _ {-\infty}^{y}f _ {X}(h(u))\vert h'(u)\vert\mathbb{1} _ {𝒴}(u)\thinspace du$ for all $y \in ℝ$, so $f _ {Y}(y) = f _ {X}(h(y))\vert h'(y)\vert\mathbb{1} _ {𝒴}(y)$ is a valid PDF.

**Note.** Before the theorem, Hansen writes the CDF as the probability of the inverse image of an interval, then differentiates separately for increasing and decreasing transformations. The following paragraph combines the cases and names the Jacobian. Section 2.11 Transformations of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 454-460; proof lines 396-436; manuscript p. 35.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L308-L376)
