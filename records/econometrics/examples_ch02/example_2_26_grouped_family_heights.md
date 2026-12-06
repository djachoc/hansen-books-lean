[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.26 grouped family heights)

**Depends on:** Definition (2.26 regression fallacy)

**Statement.**
The regression fallacy arises in related empirical situations. Suppose you sort families into groups by the heights of the parents, and then plot the average heights of each subsequent generation over time. If the population is stable, the regression property implies that the plots lines will converge – children's height will be more average than their parents. The regression fallacy is to incorrectly conclude that the population is converging. A message to be learned from this example is that such plots are misleading for inferences about convergence.

**Note (addendum).** Mathematical completion: Formally, if a stationary across-generation Markov process $\lbrace X _ {t}\rbrace _ {t \ge 0}$ satisfies $𝔼[X _ {t}] \equiv \mu$, $\mathop{\mathrm{var}}\nolimits[X _ {t}] \equiv \sigma^{2} \in (0, \infty)$, and linear CEF $𝔼[X _ {t+1} \mid X _ {t}, \ldots, X _ {0}] = (1 - \rho)\mu + \rho X _ {t}$ with ${\vert\rho\vert \lt 1}$, then for any initial parent-height group $A \in ℬ(ℝ)$ with $ℙ[X _ {0} \in A] \gt 0$, iterating `Theorem 2.2` gives $𝔼[X _ {m} \mid X _ {0} \in A] - \mu = \rho^{m}(𝔼[X _ {0} \mid X _ {0} \in A] - \mu) \to 0$ exponentially as $m \to \infty$, even though unconditional cross-sectional dispersion $\mathop{\mathrm{var}}\nolimits[X _ {m}] \equiv \sigma^{2}$ is completely constant across all $m \ge 0$.

**Note.** Section 2.26 Regression to the Mean. Source passage: Ch_02/Ch_02.md, lines 1563-1563; manuscript p. 45.
