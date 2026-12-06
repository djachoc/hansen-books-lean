[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Result (7.13 almost sure convergence implies convergence in probability)

**Depends on:** Definition 7.2, Definition 7.5

**Regime.** Sequence converging almost surely to a constant, no moment condition.

**Delivers.** Convergence in probability to the same constant.

**Statement.**
Almost sure convergence is stronger than convergence in probability in the sense that $Z _ {n} \underset{\rule{0pt}{1.6ex}a . s .}{\longrightarrow} c$ implies $Z _ {n} \xrightarrow[p]{ } c$.

**Referenced equations:**

$$
    ℙ\left[\lim _ {n \rightarrow \infty} Z _ {n}=c\right]=1 . \qquad (7.4)
$$

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}-c\right\vert \leq \delta\right]=1. \qquad (7.1)
$$

**Proof.**
The convergence (7.4) is stronger than (7.1) because it computes the probability of a limit rather than the limit of a probability.

**Note (addendum).** Mathematical completion (omitted proof and Riesz subsequence converse): Let $(Z _ {n}) _ {n \ge 1}$ and $Z$ ($Z \equiv c$ in the stated constant case) be Borel-measurable real random variables on $(\Omega, ℱ, ℙ)$ (Bass (2024, Proposition 10.2); Davidson (1994, Theorem 18.5); van der Vaart (1998, Theorem 2.7)). (1) $Z _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} Z \implies Z _ {n} \xrightarrow{p} Z$: Suppose $ℙ(E) = 1$ where $E = \lbrace\omega \in \Omega : \lim _ {n \to \infty} Z _ {n}(\omega) = Z(\omega)\rbrace \in ℱ$. Fix ${\delta \gt 0}$ and set $A _ {m,\delta} = \bigcup _ {n=m}^{\infty} \lbrace\vert Z _ {n} - Z\vert \gt \delta\rbrace \in ℱ$ ($m \ge 1$). Then $A _ {m+1,\delta} \subseteq A _ {m,\delta}$ and $\bigcap _ {m=1}^{\infty} A _ {m,\delta} = \lbrace\vert Z _ {n} - Z\vert \gt \delta \text{ i.o.}\rbrace \subseteq E^{c}$, so $ℙ(\bigcap _ {m=1}^{\infty} A _ {m,\delta}) = 0$; continuity of probability from above (requiring $ℙ(\Omega) = 1 \lt \infty$; cf. Bass (2024, Example 10.3) where $f _ {n} = \mathbb{1} _ {[n, n+1]}$ on $(ℝ, \lambda)$ converges to ${0}$ everywhere while $\lambda(\vert f _ {n}\vert \gt 1/2) = 1$) gives $0 \le ℙ[\vert Z _ {m} - Z\vert \gt \delta] \le ℙ(A _ {m,\delta}) \to 0$, proving $Z _ {n} \xrightarrow{p} Z$ by `Result (7.3 upper-tail criterion for convergence in probability)`. (2) *Failure of full converse*: For mutually independent $Z _ {n} \sim \mathop{\mathrm{Bernoulli}}\nolimits(1 / n)$ (or the typewriter intervals of Bass (2024, Example 10.7)), $Z _ {n} \xrightarrow{p} 0$, whereas $\sum _ {n=1}^{\infty} ℙ[Z _ {n} = 1] = \infty$ implies $ℙ[Z _ {n} = 1 \text{ i.o.}] = 1$ by the second Borel–Cantelli lemma (Bass (2024, Lemma 21.9); Davidson (1994, Lemma 18.2)), so $Z _ {n}$ diverges a.s. (3) *Riesz subsequence characterization* (Bass (2024, Proposition 10.2); Davidson (1994, Theorem 18.6)): $Z _ {n} \xrightarrow{p} Z$ holds *if and only if* every subsequence $(Z _ {n _ {k}}) _ {k \ge 1}$ admits a further subsequence $(Z _ {n _ {k(j)}}) _ {j \ge 1}$ with $Z _ {n _ {k(j)}} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} Z$. Indeed, if $Z _ {n} \xrightarrow{p} Z$ and $(Z _ {n _ {k}})$ is given, pick $k(1) \lt k(2) \lt \cdots$ so $ℙ[\vert Z _ {n _ {k(j)}} - Z\vert \gt 1/j] \lt 2^{-j}$; since $\sum _ {j=1}^{\infty} 2^{-j} = 1 \lt \infty$, the first Borel–Cantelli lemma (Bass (2024, Lemma 21.9)) gives $ℙ[\vert Z _ {n _ {k(j)}} - Z\vert \gt 1/j \text{ i.o.}] = 0$, hence $Z _ {n _ {k(j)}} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} Z$. Conversely, if $Z _ {n} \overset{p\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} Z$, there exist ${\delta, \eta \gt 0}$ and $n _ {1} \lt n _ {2} \lt \cdots$ with $ℙ[\vert Z _ {n _ {k}} - Z\vert \gt \delta] \ge \eta$ for all $k$, so no further subsequence of $(Z _ {n _ {k}})$ can converge to $Z$ in probability, nor therefore almost surely by (1).

**Note.** The preceding sentence contrasts the two probability statements. The chapter gives no further derivation. Section 7.13 Almost Sure Convergence and the Strong Law. Source passage: Ch_07/Ch_07.md, lines 425-425; proof lines 424-424; manuscript p. 159.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L459-L468). Also: [`result_7_13_almost_sure_convergence_implies_random`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L470-L479)
