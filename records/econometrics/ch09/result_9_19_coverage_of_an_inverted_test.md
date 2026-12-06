[Econometrics: records](../README.md) / [`ch09`](README.md)

### Result (9.19 coverage of an inverted test)

**Depends on:** Definition (9.19 test statistic inversion), Definition (9.3 Type I error and size)

**Regime.** A test at the candidate parameter value and the confidence set obtained by inverting its acceptance region, with no moment condition.

**Delivers.** Coverage probability equals one minus the Type I error probability.

**Statement.**
Thus inverting a test with good Type I error probabilities yields a confidence interval with good coverage probabilities.

**Proof.**
Since the regions are identical the probability of coverage $ℙ[\theta \in \widehat{C}]$ equals the probability of correct acceptance $ℙ[$ Accept $\mid \theta]$ which is exactly 1 minus the Type I error probability.

**Note (addendum).** Mathematical completion: Let $𝒫$ be a statistical model with parameter functional $\theta : 𝒫 \to \Theta$ and null fibers $𝒫(\theta _ {0}) := \lbrace P \in 𝒫 : \theta(P) = \theta _ {0}\rbrace$, and for each $\theta _ {0} \in \Theta$ let $S _ {0}(\theta _ {0}) = \lbrace\omega \in 𝒳 _ {n} : T _ {n}(\omega, \theta _ {0}) \le c _ {n}(\theta _ {0})\rbrace$ be the acceptance region of a test of $ℍ _ {0}(\theta _ {0}) : \theta(P) = \theta _ {0}$. Setting $\widehat{C} _ {n}(\omega) := \lbrace\theta _ {0} \in \Theta : \omega \in S _ {0}(\theta _ {0})\rbrace$ gives the **exact event identity** $\lbrace\omega \in 𝒳 _ {n} : \theta(P) \in \widehat{C} _ {n}(\omega)\rbrace = S _ {0}(\theta(P))$ for every $P \in 𝒫$ (`hansen_2022_probabilitystatistics :: Theorem 14.2`). Evaluating $P^{\otimes n}$ immediately establishes four dualities: (i) pointwise exact coverage $P^{\otimes n}(\theta(P) \in \widehat{C} _ {n}) = 1 - P^{\otimes n}(T _ {n}(\theta(P)) \gt c _ {n}(\theta(P)))$; (ii) uniform finite-sample equivalence $\inf _ {P \in 𝒫} P^{\otimes n}(\theta(P) \in \widehat{C} _ {n}) \ge 1 - \alpha \iff \sup _ {\theta _ {0} \in \Theta}\sup _ {P \in 𝒫(\theta _ {0})} P^{\otimes n}(T _ {n}(\theta _ {0}) \gt c _ {n}(\theta _ {0})) \le \alpha$; (iii) pointwise and uniform asymptotic equivalence $\liminf _ {n \to \infty}\inf _ {P \in 𝒫} P^{\otimes n}(\theta(P) \in \widehat{C} _ {n}) \ge 1 - \alpha \iff \limsup _ {n \to \infty}\sup _ {P \in 𝒫} P^{\otimes n}(T _ {n}(\theta(P)) \gt c _ {n}(\theta(P))) \le \alpha$; and (iv) false-coverage duality $P^{\otimes n}(\theta _ {1} \in \widehat{C} _ {n}) = 1 - \pi _ {n,P}(\theta _ {1})$ for every false value $\theta _ {1} \neq \theta(P)$.

**Note.** The immediately preceding sentence equates coverage of the parameter with acceptance of its true value. Section 9.19 Confidence Intervals by Test Inversion. Source passage: Ch_09/Ch_09.md, lines 821-821; proof lines 820-820; manuscript p. 243.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L415-L431)
