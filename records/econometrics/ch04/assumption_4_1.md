[Econometrics: records](../README.md) / [`ch04`](README.md)

### Assumption 4.1

**Depends on:** Definition (4.2 random sample)

**Regime.** i.i.d. observation pairs.

**Statement.**
**Assumption 4.1** The random variables $\left\lbrace\left(Y _ {1}, X _ {1}\right), \ldots,\left(Y _ {i}, X _ {i}\right), \ldots,\left(Y _ {n}, X _ {n}\right)\right\rbrace$ are independent and identically distributed.

**Note (addendum).** Mathematical completion: Formally, on a probability space $(\Omega, ℱ, ℙ)$ with integer sample size $n \ge 1$, $(Y _ {i}, X _ {i}) : (\Omega, ℱ) \to (ℝ \times ℝ^{k}, ℬ(ℝ \times ℝ^{k}))$ ($i = 1, \dots, n$) satisfy $ℙ\bigl(\bigcap _ {i=1}^{n}\lbrace(Y _ {i}, X _ {i}) \in B _ {i}\rbrace\bigr) = \prod _ {i=1}^{n} P _ {Y,X}(B _ {i})$ for all Borel sets $B _ {1}, \dots, B _ {n} \in ℬ(ℝ \times ℝ^{k})$. Crucially for conditioning on the full $n \times k$ design matrix $𝑿 = (X _ {1}, \dots, X _ {n})'$ in `Theorem 4.1` and `Theorem 4.2`, mutual independence implies that conditional on $\sigma(𝑿) = \sigma(X _ {1}, \dots, X _ {n})$, the outcomes $Y _ {1}, \dots, Y _ {n}$ (and errors $e _ {1}, \dots, e _ {n}$) are conditionally mutually independent with $ℙ(Y _ {i} \in A \mid 𝑿) = ℙ(Y _ {i} \in A \mid X _ {i})$ almost surely for every $A \in ℬ(ℝ)$.

**Note.** Section 4.2 Random Sampling. Source passage: Ch_04/Ch_04.md, lines 16-16; manuscript p. 98.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L296-L304)
