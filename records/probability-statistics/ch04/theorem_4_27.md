[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.27

**Depends on:** Theorem 4.26, Definition 4.23

**Regime.** Joint distribution of Y and X with finite absolute first moment of Y.

**Delivers.** Almost-everywhere identification of the conditional expectation.

**Statement.**
**Theorem 4.27 Identification of the Conditional Expectation**. Let $(Y, X)$ have a joint distribution. If $𝔼\vert Y\vert\lt\infty$ the conditional expectation $m(X)=𝔼[Y \mid X]$ is identified almost everywhere.

**Proof.**
Next, consider the conditional expectation. Theorem 4.26 demonstrates that $𝔼\vert Y\vert\lt\infty$ is a sufficient condition for identification.

**Note (addendum).** Mathematical completion: On $ℱ = \lbrace F _ {Y, X} \text{ on } ℝ \times ℝ^{m _ {X}} : \int \vert y\vert\thinspace dF _ {Y, X}(y, x) \lt \infty\rbrace$ (`hansen_2022_econometrics :: Theorem 2.14`), the joint CDF $F _ {Y, X}$ uniquely determines the joint Borel probability law $ℙ _ {Y, X}$ on $ℬ(ℝ \times ℝ^{m _ {X}})$, hence uniquely determines the marginal law $ℙ _ {X}$ and every integral $𝔼[\mathbb{1}\lbrace X \in A\rbrace Y] = \int _ {ℝ \times A} y\thinspace dℙ _ {Y, X}(y, x)$ for $A \in ℬ(ℝ^{m _ {X}})$; `Theorem 4.26` therefore uniquely identifies the equivalence class $[m] \in L^{1}(ℝ^{m _ {X}}, ℬ(ℝ^{m _ {X}}), ℙ _ {X})$ of $m(x) = 𝔼[Y \mid X = x]$ modulo $ℙ _ {X}$-null sets (and $m(X)$ modulo $ℙ$-null sets). At any single point $x _ {0}$ with $ℙ[X = x _ {0}] = 0$, however, the pointwise scalar $m(x _ {0}) \in ℝ$ is *not* identified without further restricting $ℱ$—for example, to laws with $x _ {0} \in \mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ admitting a version of $m$ continuous at $x _ {0}$ (if two versions $m _ {1}, m _ {2}$ are continuous at $x _ {0} \in \mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ and $m _ {1}(x _ {0}) \ne m _ {2}(x _ {0})$, then $\vert m _ {1} - m _ {2}\vert \gt 0$ on an open ball $B(x _ {0}, \delta)$ of positive $ℙ _ {X}$-measure, contradicting $ℙ _ {X}(m _ {1} = m _ {2}) = 1$).

**Note.** The preceding paragraph invokes the existence and uniqueness result. Section 4.26 Identification. Source passage: Ch_04/Ch_04.md, lines 1553-1553; proof lines 1551-1551; manuscript p. 108.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L330-L389). Also: [`theorem_4_27_identified`](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L416-L433)
