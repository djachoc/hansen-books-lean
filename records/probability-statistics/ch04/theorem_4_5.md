[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.5

**Depends on:** Definition 4.11, Theorem 4.2, Definition 4.6

**Regime.** Independent random variables with finite first absolute moments of g(X) and h(Y).

**Delivers.** Factorization of the expected product.

**Statement.**
**Theorem 4.5** If $X$ and $Y$ are independent then for any functions $g: ℝ \rightarrow ℝ$ and $h: ℝ \rightarrow ℝ$ such that $𝔼\vert g(X)\vert\lt\infty$ and $𝔼\vert h(Y)\vert\lt\infty$

$$
    𝔼[g(X) h(Y)]=𝔼[g(X)] 𝔼[h(Y)] .
$$

**Proof.**
We give the proof for continuous random variables.

$$
    \begin{aligned}
    𝔼[g(X) h(Y)] & =\int _ {-\infty}^{\infty} \int _ {-\infty}^{\infty} g(x) h(y) f(x, y) d x d y \cr
    & =\int _ {-\infty}^{\infty} \int _ {-\infty}^{\infty} g(x) h(y) f _ {X}(x) f _ {Y}(y) d x d y \cr
    & =\int _ {-\infty}^{\infty} g(x) f _ {X}(x) d x \int _ {-\infty}^{\infty} h(y) f _ {Y}(y) d y \cr
    & =𝔼[g(X)] 𝔼[h(Y)] .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (Borel measurability and general measure-theoretic proof): Assume $g : ℝ \to ℝ$ and $h : ℝ \to ℝ$ are Borel-measurable so that $g(X)$ and $h(Y)$ are random variables (`ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral` in `Mathlib`; Bass (2024, Theorem 21.10), Davidson (1994, Theorem 9.17), Davidson (1994, Corollary 10.25)). To prove the result for *all* independent $(X, Y)$—discrete, continuous, singular, or mixed, as well as independent random vectors $X \in ℝ^{m _ {X}}$ and $Y \in ℝ^{m _ {Y}}$—recall from `Definition 4.11` that $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$ means $ℙ _ {X, Y} = ℙ _ {X} \otimes ℙ _ {Y}$ on $ℬ(ℝ^{2})$. First, applying Tonelli's theorem (Bass (2024, Theorem 11.3)) to the nonnegative Borel function $(x, y) \mapsto \vert g(x)\vert\thinspace\vert h(y)\vert$ gives $𝔼\vert g(X)h(Y)\vert$ ${} = \iint _ {ℝ^{2}} \vert g(x)\vert\thinspace\vert h(y)\vert\thinspace d(ℙ _ {X} \otimes ℙ _ {Y})(x, y)$ ${} = \left(\int _ {ℝ} \vert g(x)\vert\thinspace dℙ _ {X}(x)\right)\left(\int _ {ℝ} \vert h(y)\vert\thinspace dℙ _ {Y}(y)\right)$ ${} = 𝔼\vert g(X)\vert\thinspace 𝔼\vert h(Y)\vert$ ${} \lt \infty$, proving automatically that $g(X)h(Y) \in L^{1}(ℙ)$ without assuming product integrability in advance! Second, because $(x, y) \mapsto g(x)h(y)$ belongs to $L^{1}(ℙ _ {X} \otimes ℙ _ {Y})$, Fubini's theorem (Bass (2024, Theorem 11.3)) yields $𝔼[g(X)h(Y)] = \int _ {ℝ} g(x)\left(\int _ {ℝ} h(y)\thinspace dℙ _ {Y}(y)\right)dℙ _ {X}(x) = 𝔼[g(X)]\thinspace 𝔼[h(Y)]$ (and by Tonelli's theorem alone, the same identity holds in $[0, \infty]$ for any nonnegative Borel functions $g, h \ge 0$; also note in the display immediately following the proof that $F(x, y) = F _ {X}(x)F _ {X}(y)$ is a typographical slip for $F _ {X}(x)F _ {Y}(y){}$).

**Note.** The printed proof treats the continuous case. Section 4.11 Independence. Source passage: Ch_04/Ch_04.md, lines 540-544; proof lines 546-557; manuscript p. 90.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L106-L115)
