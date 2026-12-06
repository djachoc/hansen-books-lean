[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.5

**Depends on:** Theorem 7.4, Definition 7.3

**Regime.** i.i.d. observations with a finite first absolute moment.

**Delivers.** Consistency of the sample mean for the population expectation.

**Statement.**
**Theorem 7.5** If $X _ {i}$ are independent and identically distributed and $𝔼\vert X\vert\lt\infty$, then $\widehat{\mu}=\bar{X} _ {n}$ is consistent for the population expectation $\mu=𝔼[X]$.

**Proof.**
The WLLN states that the sample mean converges in probability to the population expectation. In general, an estimator which converges in probability to the population value is called **consistent**.

**Note (addendum).** Mathematical completion: Over the nonparametric family $𝒫 _ {1} = \lbrace P \text{ on } ℝ : \int \vert x\vert\thinspace dP(x) \lt \infty\rbrace$ under i.i.d. sampling $(X _ {1}, \dots, X _ {n}) \sim P^{\otimes n}$, `Theorem 7.4` gives $\bar{X} _ {n} \xrightarrow{p} \int x\thinspace dP(x) = \mu(P)$ under $ℙ _ {P}$ for each fixed $P \in 𝒫 _ {1}$, satisfying `Definition 7.3` for the estimator sequence $\widehat{\mu} _ {n} = \bar{X} _ {n}$ (companion `hansen_2022_econometrics :: Theorem 6.1` and `hansen_2022_econometrics :: Definition 6.3`).

**Note.** The paragraph before Definition 7.3 identifies the WLLN conclusion with consistency. Section 7.5 Weak Law of Large Numbers. Source passage: Ch_07/Ch_07.md, lines 159-159; proof lines 155-155; manuscript p. 153.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L442-L452). Also: [`theorem_7_5_pi`](../../../lean/Hansen_PSE/Ch07/ProductFormConsistency.lean#L20-L59), [`theorem_7_5_model`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L454-L483)
