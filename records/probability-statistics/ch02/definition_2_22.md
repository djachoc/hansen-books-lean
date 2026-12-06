[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.22

**Depends on:** Definition 2.13

**Statement.**
**Definition 2.22** The **characteristic function (CF)** of $X$ is $C(t)=𝔼[\exp (i t X)]$ where $i=\sqrt{-1}$.

**Note (addendum).** Mathematical completion: Since Definition 2.13 and Definition 2.23 define expectation only for *real-valued* random variables, the complex expectation in `MeasureTheory.charFun` (Mathlib) is defined componentwise via Euler's identity $\exp(itX) = \cos(tX) + i\sin(tX)$ as $C(t) := 𝔼[\cos(tX)] + i𝔼[\sin(tX)] \in ℂ$. Because $\cos(tx)$ and $\sin(tx)$ are continuous (hence Borel measurable) and bounded by ${1}$ on $ℝ$, $𝔼\vert\cos(tX)\vert \le 1$, $𝔼\vert\sin(tX)\vert \le 1$, and $\vert\exp(itX)\vert = 1$ everywhere on $S$; hence $C(t)$ is finite for *every* random variable $X$ and all $t \in ℝ$, satisfies $C(0) = 1$, $\vert C(t)\vert \le 𝔼\vert e^{itX}\vert = 1$ (Davidson (1994, Theorem 11.3)), and $C(-t) = \overline{C(t)}$, is uniformly continuous on $ℝ$ (Bass (2024, Proposition 21.37)), factors under independence as $C _ {X+Y}(t) = C _ {X}(t)C _ {Y}(t)$ (Bass (2024, Proposition 21.38)), has $k$-th derivative $C^{(k)}(0) = i^{k}𝔼[X^{k}]$ whenever $𝔼\vert X\vert^{k} \lt \infty$ (Bass (2024, Proposition 21.43) and Davidson (1994, Corollary 11.5)), and—unlike the MGF—uniquely determines the Borel law $ℙ _ {X}$ without any moment condition by Lévy's inversion theorem (Bass (2024, Theorem 21.39), Bass (2024, Corollary 21.40), and Davidson (1994, Theorem 11.12)).

**Note.** The source observes that the complex exponential is bounded, so the characteristic function exists for every random variable. Section 2.25 Characteristic Function. Source passage: Ch_02/Ch_02.md, lines 1336-1336; manuscript p. 51.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
