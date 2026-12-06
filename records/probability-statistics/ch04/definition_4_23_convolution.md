[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition (4.23 convolution)

**Depends on:** Definition 4.5

**Statement.**
The representation $\int _ {-\infty}^{\infty} f _ {X}(s) f _ {Y}(z-s) d s$ is known as the **convolution** of $f _ {X}$ and $f _ {Y}$.

**Note (addendum).** Mathematical completion: In analysis and `Mathlib` (`MeasureTheory.convolution`), Young's convolution inequality (Bass (2024, Proposition 15.7)) guarantees for any $f _ {X}, f _ {Y} \in L^{1}(ℝ)$ that $(f _ {X} \ast f _ {Y})(z) := \int _ {-\infty}^{\infty} f _ {X}(s)f _ {Y}(z - s)\thinspace ds$ converges absolutely for $\lambda _ {1}$-a.e. $z \in ℝ$ with $\Vert f _ {X} \ast f _ {Y}\Vert _ {L^{1}} \le \Vert f _ {X}\Vert _ {L^{1}}\Vert f _ {Y}\Vert _ {L^{1}}$, commutativity, associativity, and Fourier/characteristic-function multiplication $\widehat{f _ {X} \ast f _ {Y}}(t) = \widehat{f _ {X}}(t)\widehat{f _ {Y}}(t)$ (Bass (2024, Proposition 16.4), Bass (2024, Proposition 21.38)); for arbitrary independent random variables $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$ (even when neither has a density), the CDF of $Z = X + Y$ is given by the Lebesgue–Stieltjes convolution $F _ {Z}(z) = \int _ {-\infty}^{\infty} F _ {X}(z - y)\thinspace dF _ {Y}(y) = \int _ {-\infty}^{\infty} F _ {Y}(z - x)\thinspace dF _ {X}(x)$ (Davidson (1994, Theorem 11.1)).

**Note.** Section 4.23 Convolutions. Source passage: Ch_04/Ch_04.md, lines 1359-1359; manuscript p. 105.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
