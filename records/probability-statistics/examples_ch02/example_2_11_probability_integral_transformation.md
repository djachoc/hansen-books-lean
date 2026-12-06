[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.11 probability integral transformation)

**Depends on:** Definition 2.7, Definition 2.9

**Statement.**
**Example**: Let $X$ have any continuous and invertible (strictly increasing) CDF $F _ {X}(x)$. Define the random variable $Y=F _ {X}(X)$. $Y$ has support $𝒴=[0,1]$. The CDF of $Y$ is

$$
    \begin{aligned}
    F _ {Y}(y) & =ℙ[Y \leq y] \cr
    & =ℙ\left[F _ {X}(X) \leq y\right] \cr
    & =ℙ\left[X \leq F _ {X}^{-1}(y)\right] \cr
    & =F _ {X}\left(F _ {X}^{-1}(y)\right) \cr
    & =y
    \end{aligned}
$$

on $[0, 1]$. Taking the derivative we find the PDF

$$
    f _ {Y}(y)=\frac{d}{d y} y=1 .
$$

This is the density function of a $U[0,1]$ random variable. Thus $Y \sim U[0,1]$.

The transformation $Y=F _ {X}(X)$ is known as the **Probability Integral Transformation**. The fact that this transformation renders $Y$ to be uniformly distributed regardless of the initial distribution $F _ {X}$ is quite wonderful.

**Note (addendum).** Mathematical completion: (1) Even in the printed invertible case, $F _ {X}^{-1}(y)$ is defined in $ℝ$ for $y \in (0, 1)$ (since $F _ {X}(x) \in (0, 1)$ for all $x \in ℝ$ when $X$ has unbounded support like $\mathrm{N}(0, 1){}$), giving $F _ {Y}(y) = y$ on $(0, 1)$, while $0 \le F _ {X}(X) \le 1$ gives $F _ {Y}(y) = 0$ for $y \lt 0$, $F _ {Y}(y) = 1$ for $y \ge 1$, and right-continuity gives $F _ {Y}(0) = \lim _ {y\downarrow 0}y = 0$. (2) Crucially, *invertibility (strict increasingness) of* $F _ {X}$ *is unnecessary*: $Y = F _ {X}(X) \sim U[0, 1]$ holds for *every* continuous CDF $F _ {X}$ (Definition 2.8), even with flat plateaus or singular support (such as the Cantor CDF in Bass (2024, Example 4.11)). Proof: Fix $y \in (0, 1)$ and let $S _ {y} := \lbrace x \in ℝ : F _ {X}(x) \le y\rbrace$; by parts 2–3 of Theorem 2.2, $S _ {y}$ is nonempty and bounded above, so $b _ {y} := \sup S _ {y} \in ℝ$ is finite. Monotonicity and continuity of $F _ {X}$ at $b _ {y}$ imply $F _ {X}(b _ {y}) = y$ and $S _ {y} = (-\infty, b _ {y}]$, whence $F _ {Y}(y) = ℙ[F _ {X}(X) \le y] = ℙ[X \in S _ {y}] = ℙ[X \le b _ {y}] = F _ {X}(b _ {y}) = y$ for all $y \in (0, 1)$. (3) Conversely, continuity of $F _ {X}$ *is* necessary for $F _ {X}(X) \sim U[0, 1]$ (unlike the inverse quantile transform $F _ {X}^{-1}(U) \sim F _ {X}$ in Bass (2024, Proposition 21.2) and Davidson (1994, Theorem 8.5), which holds for all CDFs): if $F _ {X}$ has a jump $ℙ[X = x _ {0}] = p \gt 0$, then $ℙ[Y = F _ {X}(x _ {0})] \ge ℙ[X = x _ {0}] = p \gt 0$, so $Y$ has an atom and cannot be $U[0, 1]$.

**Note.** Section 2.11 Transformations of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 504-524; manuscript p. 36.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
