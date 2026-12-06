[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Result (4.7 expectation using the marginal density)

**Depends on:** Definition 4.5, Definition 4.6

**Regime.** Bivariate distribution with a joint density. The integrand depends on X alone.

**Delivers.** The expectation of X as an integral of x against the marginal density of X.

**Statement.**
In particular the expected value of a variable is

$$
    𝔼[X]=\int _ {-\infty}^{\infty} \int _ {-\infty}^{\infty} x f(x, y) d x d y=\int _ {-\infty}^{\infty} x f _ {X}(x) d x .
$$

**Proof.**
If $g(X)$ only depends on one of the variables the expectation can be written in terms of the marginal density

$$
    𝔼[g(X)]=\int _ {-\infty}^{\infty} \int _ {-\infty}^{\infty} g(x) f(x, y) d x d y=\int _ {-\infty}^{\infty} g(x) f _ {X}(x) d x .
$$

**Note (addendum).** Mathematical completion: Requires $g : ℝ \to ℝ$ to be Borel-measurable with $𝔼\vert g(X)\vert = \int _ {-\infty}^{\infty} \vert g(x)\vert f _ {X}(x)\thinspace dx \lt \infty$ (specifically $𝔼\vert X\vert = \int _ {-\infty}^{\infty} \vert x\vert f _ {X}(x)\thinspace dx \lt \infty$ for $g(x) = x$; Davidson (1994, Theorem 9.16)). Notice that the printed display writes $dx\thinspace dy$ (integrating $x$ inside and $y$ outside), whereas substituting $f _ {X}(x) = \int _ {-\infty}^{\infty} f(x, y)\thinspace dy$ requires integrating $y$ inside and $x$ outside: by Tonelli's theorem (Bass (2024, Theorem 11.3)), $\iint _ {ℝ^{2}} \vert g(x)\vert f(x, y)\thinspace dx\thinspace dy = \int _ {-\infty}^{\infty} \vert g(x)\vert\left(\int _ {-\infty}^{\infty} f(x, y)\thinspace dy\right)dx = \int _ {-\infty}^{\infty} \vert g(x)\vert f _ {X}(x)\thinspace dx \lt \infty$, so Fubini's theorem (`MeasureTheory.integral_prod` in `Mathlib`, Bass (2024, Theorem 11.3)) justifies reversing the integration order to $\int _ {-\infty}^{\infty} g(x)\left(\int _ {-\infty}^{\infty} f(x, y)\thinspace dy\right)dx = \int _ {-\infty}^{\infty} g(x)f _ {X}(x)\thinspace dx$ (more generally, for any bivariate law $ℙ _ {X, Y}$ without densities, $ℙ _ {X} = \mathop{\mathrm{Prod.fst}}\nolimits _ {\ast}ℙ _ {X, Y}$ gives $\int _ {ℝ^{2}} g(x)\thinspace dℙ _ {X, Y}(x, y) = \int _ {ℝ} g(x)\thinspace dℙ _ {X}(x)$ by `MeasureTheory.integral_map` in `Mathlib` and Bass (2024, Proposition 21.3)).

**Note.** The preceding paragraph gives the reduction for a general function of X, then the book specializes it to X. Section 4.7 Bivariate Expectation. Source passage: Ch_04/Ch_04.md, lines 266-270; proof lines 260-264; manuscript p. 83.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L305-L318)
