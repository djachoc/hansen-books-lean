[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.10

**Depends on:** Definition 2.9

**Statement.**
**Definition 2.10** The **support** $𝒳$ of a continuous random variable is the smallest set containing $\lbrace x : f(x)\gt0\rbrace$.

**Note (addendum).** Mathematical completion: Literally, the smallest set containing $\lbrace x : f(x) \gt 0\rbrace$ is $\lbrace x : f(x) \gt 0\rbrace$ itself, which depends on the choice of Lebesgue-a.e. representative of $f$ (e.g., altering $f$ of $U[0, 1]$ at ${0}$, ${1}$, or on $ℚ$ changes $\lbrace x : f(x) \gt 0\rbrace$ without changing the law of $X$). In measure theory (`Measure.support` in Mathlib; see Davidson (1994, Theorem 8.1)), the intrinsic *topological support* of $ℙ _ {X}$ is the smallest *closed* set $C \subset ℝ$ with $ℙ[X \in C] = 1$, equivalently the set of points of increase of $F$: $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X}) = \lbrace x \in ℝ : \forall \epsilon \gt 0,\mkern5mu F(x + \epsilon) - F(x - \epsilon) \gt 0\rbrace$, which depends only on the distribution of $X$ and equals the closure $\overline{\lbrace x : f(x) \gt 0\rbrace}$ whenever $f$ is continuous on its open positivity domain (in subsequent examples Hansen uses both the closed topological support, such as $[0, 1]$ for $U[0, 1]$, and the open positivity set $\lbrace x : f(x) \gt 0\rbrace$, such as $(0, \infty)$ for $-\log U$).

**Note.** Section 2.10 Density Functions. Source passage: Ch_02/Ch_02.md, lines 388-388; manuscript p. 34.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
