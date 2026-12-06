[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.2

**Depends on:** Result (7.3 upper-tail criterion for convergence in probability), Theorem 7.1

**Regime.** Sequence of random variables with variance tending to zero.

**Delivers.** Convergence in probability of the centered sequence to zero.

**Statement.**
**Theorem 7.2** For any sequence of random variables $Z _ {n}$ such that $\mathop{\mathrm{var}}\nolimits\left[Z _ {n}\right] \rightarrow 0$ then $Z _ {n}-𝔼\left[Z _ {n}\right] \xrightarrow[p]{ } 0$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

**Proof.**
Now return to Example 3 from Section 7.3. By Chebyshev's inequality and the assumption $\sigma _ {n}^{2} \rightarrow 0$

$$
    ℙ\left[\left\vert Z _ {n}-𝔼\left[Z _ {n}\right]\right\vert\gt\delta\right] \leq \frac{\sigma _ {n}^{2}}{\delta^{2}} \rightarrow 0 .
$$

This is the same as (7.1). Hence $\sigma _ {n}^{2} \rightarrow 0$ is sufficient for (7.1).

**Note (addendum).** Mathematical completion: Assume $(Z _ {n}) _ {n \ge 1}$ is a sequence of Borel-measurable real random variables with $𝔼[Z _ {n}^{2}] \lt \infty$ for all $n \ge 1$ (so $𝔼[Z _ {n}] \in ℝ$ and $\sigma _ {n}^{2} = \mathop{\mathrm{var}}\nolimits[Z _ {n}] \in [0, \infty)$ are finite; if $𝔼[Z _ {n}^{2}] \lt \infty$ holds only for $n \ge N _ {0}$, the centered variables and tail probabilities are well-defined for $n \ge N _ {0}$). For every ${\delta \gt 0}$, monotonicity of probability on $\lbrace\vert Z _ {n} - 𝔼[Z _ {n}]\vert \gt \delta\rbrace \subseteq \lbrace\vert Z _ {n} - 𝔼[Z _ {n}]\vert \ge \delta\rbrace$ and `Theorem 7.1` give $0 \le ℙ[\vert Z _ {n} - 𝔼[Z _ {n}]\vert \gt \delta] \le ℙ[\vert Z _ {n} - 𝔼[Z _ {n}]\vert \ge \delta] \le \mathop{\mathrm{var}}\nolimits[Z _ {n}] / \delta^{2} \to 0$, so $\lim _ {n \to \infty} ℙ[\vert Z _ {n} - 𝔼[Z _ {n}]\vert \gt \delta] = 0$ by the squeeze theorem, which gives $Z _ {n} - 𝔼[Z _ {n}] \xrightarrow{p} 0$ by `Result (7.3 upper-tail criterion for convergence in probability)` (an $L^{2}$ instance of $L^{p}$ convergence implying convergence in probability: Bass (2024, Proposition 10.5); Davidson (1994, Theorem 18.13); companion `hansen_2022_econometrics :: Theorem 6.11`).

**Note.** The return to Example 3 immediately before the theorem supplies its Chebyshev bound. There σₙ² denotes the variance of Zₙ. Section 7.4 Chebyshev's Inequality. Source passage: Ch_07/Ch_07.md, lines 128-128; proof lines 120-126; manuscript p. 152.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L119-L135). Also: [`theorem_7_2_eventually`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L137-L155)
