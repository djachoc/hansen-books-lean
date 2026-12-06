[Econometrics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.14

**Depends on:** Definition 2.10, Theorem 2.13

**Regime.** Arbitrary joint distribution with E&#124;Y&#124; finite.

**Delivers.** Almost-everywhere identification of the conditional expectation.

**Statement.**
**Theorem 2.14 Identification of the Conditional Expectation**
If $𝔼\vert Y\vert\lt\infty$, the conditional expectation $m(x)=𝔼[Y \mid X=x]$ is identified almost everywhere.

**Proof.**
Next, consider the conditional expectation. Theorem 2.13 demonstrates that $𝔼\vert Y\vert\lt\infty$ is a sufficient condition for identification.

**Note (addendum).** Mathematical completion: On the observable joint-distribution class $ℱ := \lbrace F _ {Y, X} \text{ on } ℝ \times ℝ^{k} : \int _ {ℝ \times ℝ^{k}} \vert y\vert\thinspace dF _ {Y, X}(y, x) \lt \infty\rbrace$ (`hansen_2022_probabilitystatistics :: Theorem 4.27`), the joint CDF $F _ {Y, X}$ uniquely determines the joint Borel law $ℙ _ {Y, X}$ on $ℬ(ℝ \times ℝ^{k})$, hence uniquely determines the marginal law $ℙ _ {X}$ and the map $𝒳 \mapsto \int _ {ℝ \times 𝒳} y\thinspace dℙ _ {Y, X}(y, x) = 𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace Y]$ for all $𝒳 \in ℬ(ℝ^{k})$. By `Theorem 2.13`, $F _ {Y, X} \in ℱ$ therefore uniquely identifies the equivalence class $[m] \in L^{1}(ℝ^{k}, ℬ(ℝ^{k}), ℙ _ {X})$ of $m(x) = 𝔼[Y \mid X = x]$ modulo $ℙ _ {X}$-null sets. Note the sharp pointwise distinction: at any single point $x _ {0} \in ℝ^{k}$ with $ℙ[X = x _ {0}] = 0$, the scalar value $m(x _ {0}) \in ℝ$ is *not* identified on $ℱ$ (changing $m(x _ {0})$ at one non-atomic point preserves (2.57)) unless $ℱ$ is further restricted to laws with $x _ {0} \in \mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ admitting a version of $m$ continuous at $x _ {0}$ (if $m _ {1}, m _ {2}$ are continuous at $x _ {0} \in \mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ and $m _ {1}(x _ {0}) \ne m _ {2}(x _ {0})$, then $\vert m _ {1} - m _ {2}\vert \gt 0$ on an open ball $B(x _ {0}, \delta)$ of positive $ℙ _ {X}$-measure, contradicting $ℙ _ {X}(m _ {1} = m _ {2}) = 1$).

**Note.** The sentence immediately before the box invokes almost-everywhere uniqueness from Theorem 2.13. Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1866-1867; proof lines 1864-1864; manuscript p. 55.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L2658-L2715)
