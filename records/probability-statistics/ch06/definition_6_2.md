[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition 6.2

**Depends on:** Definition 6.1

**Statement.**
**Definition 6.2** A collection of random vectors $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ is a **random sample** from the population $F$ if $X _ {i}$ are independent and identically distributed with distribution $F$.

**Note (addendum).** Mathematical completion: For any distribution function $F$ on $ℝ^{m}$ (inducing Borel probability measure $\mu _ {F}$) and integer $n \ge 1$, a canonical probability space carrying a random sample from $F$ always exists via the product space $(\Omega, 𝒜, ℙ) = ((ℝ^{m})^{n}, ℬ(ℝ^{m})^{\otimes n}, \mu _ {F}^{\otimes n})$ with coordinate projections $X _ {i}(\omega _ {1}, \dots, \omega _ {n}) = \omega _ {i}$ (extending to infinite i.i.d. sequences on $(ℝ^{m})^{ℕ}$ by Kolmogorov's extension theorem, Bass (2024, Proposition 21.2) and Bass (2024, Theorem 21.48); companion `hansen_2022_econometrics :: Definition (4.2 random sample)` and `hansen_2022_econometrics :: Assumption 4.1`). Note that in the finite-population survey metaphor below ($n$ units drawn *without* replacement from a finite population of size $N$), observations are exchangeable with identical marginals rather than mutually independent (for scalar population variance $\sigma^{2}$ and $2 \le n \le N$, $\mathop{\mathrm{cov}}\nolimits(X _ {i}, X _ {j}) = -\frac{\sigma^{2}}{N - 1}$ for $i \ne j$, converging to i.i.d. sampling only as $N \to \infty$ or under sampling *with* replacement; cf. Kallenberg (2005, Definition (factorial measure and urn sequence)), Kallenberg (2005, Proposition 1.8), and Kallenberg (2005, Proposition 1.12)).

**Note.** Section 6.2 Samples. Source passage: Ch_06/Ch_06.md, lines 19-19; manuscript p. 128.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Kallenberg, Olav (2005): *Probabilistic Symmetries and Invariance Principles*, Springer. · [DOI 10.1007/0-387-28861-9](https://doi.org/10.1007/0-387-28861-9) · [ISBN 978-0-387-25115-8](https://openlibrary.org/isbn/9780387251158)
