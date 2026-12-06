[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition A.7

**Depends on:** Definition A.5, Definition A.6

**Statement.**
**Definition A.7** The series $S _ {n}$ is **absolutely convergent** if $\sum _ {i=1}^{n}\left\vert a _ {i}\right\vert$ is convergent.

**Note (addendum).** Mathematical completion: In $ℝ$ (or $ℂ$), every absolutely convergent series is convergent (`Definition A.6`; Davidson (1994, Theorem 2.24), Rudin (1976, Theorem 3.45), and `Summable.of_norm` in `Mathlib`): let $T _ {n} := \sum _ {i=1}^{n} \vert a _ {i}\vert$; if $(T _ {n})$ converges, then for any $j \gt m \ge 1$ the triangle inequality gives $\vert S _ {j} - S _ {m}\vert = \vert\sum _ {i=m+1}^{j} a _ {i}\vert \le \sum _ {i=m+1}^{j} \vert a _ {i}\vert = T _ {j} - T _ {m}$, so $(S _ {n})$ satisfies the Cauchy criterion (`Theorem A.2`) and converges to a finite limit $S = \sum _ {i=1}^{\infty} a _ {i}$ satisfying $\vert\sum _ {i=1}^{\infty} a _ {i}\vert \le \sum _ {i=1}^{\infty} \vert a _ {i}\vert$ (`hansen_2022_econometrics :: Result (Triangle Inequality B.9)`). Moreover, an absolutely convergent series converges to the same sum under every bijection (rearrangement) $\pi : ℕ _ {\ge 1} \to ℕ _ {\ge 1}$ (Rudin (1976, Theorem 3.55); used in discrete expectations `Definition 2.5`), whereas conditionally convergent series such as $\sum _ {i=1}^{n} (-1)^{i-1}i^{-1} \to \log 2$ do not.

**Note.** Section A.2 Series. Source passage: Appendix_A/Appendix_A.md, lines 35-35; manuscript p. 372.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
