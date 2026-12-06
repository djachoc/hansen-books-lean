[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Definition 14.3

**Depends on:** Definition 14.2

**Statement.**
**Definition 14.3** A $1-\alpha$ **confidence interval** for $\theta$ is an interval estimator $C=[L, U]$ which has coverage probability $1-\alpha$.

**Note (addendum).** Mathematical completion: Implicitly assumes $\alpha \in (0, 1)$ (or $[0, 1]$ in boundary cases) and evaluates $ℙ _ {F}[\theta(F) \in C] = 1 - \alpha$ pointwise at the true distribution $F \in ℱ$. Note the crucial formalization distinction between exact nominal coverage $ℙ _ {F}[\theta(F) \in C] = 1 - \alpha$ stated here and the standard conservative $\text{confidence-level-}1 - \alpha$ convention $ℙ _ {F}[\theta(F) \in C] \ge 1 - \alpha$ (Neyman (1937); Lehmann and Romano (2005, Section 3.5); `hansen_2022_econometrics :: Definition (5.10 confidence interval and coverage probability)`; `hansen_2022_econometrics :: Definition (7.13 confidence interval)`): in discrete models (such as the Bernoulli model in `Exercise 14.9`), the map $p \mapsto ℙ _ {p}[p \in C]$ is a piecewise polynomial jumping across parameter values as $p$ crosses observed endpoint values, making exact equality $1 - \alpha$ for all $p \in (0, 1)$ impossible for any non-randomized interval estimator; moreover, `Theorem 14.1` (whose proof writes $ℙ[\theta _ {0} \in C] \ge 1 - \alpha$) as well as Sections 14.3 and 14.9 (when calling wider intervals valid, cf. `hansen_2022_econometrics :: Theorem 5.10`) rely on the conservative $\ge 1 - \alpha$ lower-bound convention.

**Note.** Section 14.2 Definitions. Source passage: Ch_14/Ch_14.md, lines 19-19; manuscript p. 296.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (3) Neyman, Jerzy (1937): “Outline of a theory of statistical estimation based on the classical theory of probability,” *Philosophical Transactions of the Royal Society of London, Series A*, 236, 333-380. · [DOI 10.1098/rsta.1937.0005](https://doi.org/10.1098/rsta.1937.0005)
