[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Definition 14.4

**Depends on:** Definition 14.2

**Statement.**
**Definition 14.4** The **asymptotic coverage probability** of interval estimator $C$ is $\liminf\limits _ {n \rightarrow \infty} ℙ[\theta \in C]$.

**Note (addendum).** Mathematical completion: Formally (`hansen_2022_econometrics :: Definition (7.13 asymptotic coverage probability)`), $C$ denotes a sequence of interval estimators $\lbrace C _ {n}\rbrace _ {n \ge 1}$ with $C _ {n} = [L _ {n}(X _ {1}, \dots, X _ {n}), U _ {n}(X _ {1}, \dots, X _ {n})]$ indexed by sample size $n \in ℕ$, and $\liminf _ {n \to \infty} ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}] \in [0, 1]$ is evaluated pointwise at a single fixed data-generating distribution $F \in ℱ$ (holding both $F$ and $\theta = \theta(F)$ fixed as $n \to \infty$). Because $[0, 1]$ is compact and order-complete, $\liminf _ {n \to \infty} a _ {n} = \sup _ {m \ge 1}\inf _ {n \ge m} a _ {n} \in [0, 1]$ exists for every sequence $a _ {n} = ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}] \in [0, 1]$, even when lattice discreteness causes finite-sample coverage probabilities to oscillate across $n$ without an ordinary limit (and coincides with $\lim _ {n \to \infty} ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}]$ whenever the ordinary limit exists).

**Note.** Section 14.2 Definitions. Source passage: Ch_14/Ch_14.md, lines 29-29; manuscript p. 297.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
