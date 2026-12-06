[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.25

**Depends on:** Theorem 4.24, Theorem 4.2, Definition 4.5

**Regime.** Independent random variables with densities, no moment condition.

**Delivers.** Density of the sum as the convolution of the two densities.

**Statement.**
**Theorem 4.25 Convolution Theorem**. If $X$ and $Y$ are independent random variables with densities $f _ {X}(x)$ and $f _ {Y}(y)$ then the density of $Z=X+Y$ is

$$
    f _ {Z}(z)=\int _ {-\infty}^{\infty} f _ {X}(s) f _ {Y}(z-s) d s=\int _ {-\infty}^{\infty} f _ {X}(z-s) f _ {Y}(s) d s .
$$

**Proof.**
Define the transformation ( $X, Y$ ) to ( $W, Z$ ) where $Z=X+Y$ and $W=X$. The Jacobian is 1. The joint density of $(W, Z)$ is $f _ {X}(w) f _ {Y}(z-w)$. The marginal density of $Z$ is obtained by integrating out $W$, which is the first stated result. The second can be obtained by transformation of variables.

**Note (addendum).** Mathematical completion: Independence gives $ℙ _ {X, Y} = ℙ _ {X} \otimes ℙ _ {Y}$ (`Definition 4.11`), and the product of the laws $f _ {X}(x)\thinspace dx$ and $f _ {Y}(y)\thinspace dy$ has density $f _ {X}(x)f _ {Y}(y)$ (`MeasureTheory.prod_withDensity` in `Mathlib`), so $(X, Y)$ has joint density $f _ {X, Y}(x, y) = f _ {X}(x)f _ {Y}(y)$ on $ℝ^{2}$; the linear bijection $g(x, y) = (x, x + y)$ is a global $C^{\infty}$-diffeomorphism of $ℝ^{2}$ onto $ℝ^{2}$ with inverse $h(w, z) = (w, z - w)$ satisfying $\det(\frac{\partial h}{\partial(w, z)^{\prime}}) = 1 \cdot 1 - 0 \cdot (-1) = 1$, so `Theorem 4.24` yields $f _ {W, Z}(w, z) = f _ {X}(w)f _ {Y}(z - w)$. Because $(s, z) \mapsto f _ {X}(s)f _ {Y}(z - s) \ge 0$ is jointly Borel-measurable, Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3), Bass (2024, Proposition 15.7)) guarantees that $f _ {Z}(z) = \int _ {-\infty}^{\infty} f _ {X}(s)f _ {Y}(z - s)\thinspace ds$ is Borel-measurable with $\int _ {-\infty}^{\infty} f _ {Z}(z)\thinspace dz = 1$, and hence finite for Lebesgue-almost every $z \in ℝ$ (note that for unbounded $L^{1}$ densities $f _ {Z}(z)$ can equal $+\infty$ on a $\lambda _ {1}$-null set—e.g., $f _ {X}(x) = \frac{1}{2\sqrt{x}}\mathbb{1} _ {(0, 1)}(x)$ and $f _ {Y}(y) = \frac{1}{2\sqrt{-y}}\mathbb{1} _ {(-1, 0)}(y)$ give $f _ {Z}(0) = \int _ {0}^{1}\frac{ds}{4s} = +\infty$—where setting $f _ {Z}(z) := 0$ yields a real-valued density everywhere). Finally, the affine change of variables $u = z - s$ ($d s = -d u$, swapping $\pm\infty$) gives $\int _ {-\infty}^{\infty} f _ {X}(s)f _ {Y}(z - s)\thinspace ds = \int _ {-\infty}^{\infty} f _ {X}(z - u)f _ {Y}(u)\thinspace du$.

**Note.** Section 4.23 Convolutions. Source passage: Ch_04/Ch_04.md, lines 1351-1355; proof lines 1357-1357; manuscript p. 104.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L248-L258)
