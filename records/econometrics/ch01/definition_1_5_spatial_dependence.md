[Econometrics: records](../README.md) / [`ch01`](README.md)

### Definition (1.5 spatial dependence)

**Depends on:** Definition (1.5 clustered samples), Definition (1.5 time series data)

**Statement.**
Spatial dependence is another model of interdependence. The observations are treated as mutually dependent according to a spatial measure (for example, geographic proximity). Unlike clustering, spatial models allow all observations to be mutually dependent, and typically rely on explicit modeling of the dependence relationships. Spatial dependence can also be viewed as a generalization of time series dependence.

**Note (addendum).** Mathematical completion: Formally, observations $\lbrace W _ {i, n} : i \in D _ {n}\rbrace$ are indexed by locations $s _ {i}$ in a finite sampling set $D _ {n}$ inside a metric space $(𝒮, \rho)$ (typically $𝒮 \subseteq ℝ^{d}$, $d \ge 1$), and are naturally formulated as a triangular array indexed by $n = \vert D _ {n}\vert$ because simultaneous spatial specifications such as Cliff-Ord spatial autoregressions $𝒀 _ {n} = \lambda 𝑴 _ {n}𝒀 _ {n} + 𝑿 _ {n}\beta + \varepsilon _ {n}$ make the joint law of every unit depend on $n$ and require nonsingularity $\det(𝑰 _ {n} - \lambda 𝑴 _ {n}) \ne 0$ for reduced-form well-posedness $𝒀 _ {n} = (𝑰 _ {n} - \lambda 𝑴 _ {n})^{-1}(𝑿 _ {n}\beta + \varepsilon _ {n})$. Generalizing time series ($d = 1$) to $d \ge 2$ introduces two structural differences: $ℝ^{d}$ ($d \ge 2$) admits no canonical unidirectional past-to-future filtration, and the cardinality of spherical shells grows at rate $O(r^{d-1})$ with distance $r$, so large-sample laws of large numbers and central limit theorems require increasing-domain asymptotics (uniform minimum separation $\rho(s _ {i}, s _ {j}) \ge \rho _ {0} \gt 0$ for $i \ne j$ as $\vert D _ {n}\vert \to \infty$, rather than bounded-domain infill asymptotics) paired with spatial $\alpha$-mixing or near-epoch dependence coefficients decaying rapidly enough in set distance $\rho(U, V) = \inf _ {i \in U, j \in V}\rho(s _ {i}, s _ {j})$ to summably dominate $r^{d-1}$ (Jenish and Prucha (2009, Assumption 1 and Theorem 1)).

**Note.** Section 1.5 Standard Data Structures. Source passage: Ch_01/Ch_01.md, lines 89-89; manuscript p. 5.

**Note (references).** (1) Jenish, N. and I. R. Prucha (2009), "Central limit theorems and uniform laws of large numbers for arrays of random fields", Journal of Econometrics 150(1), 86-98. · [DOI 10.1016/j.jeconom.2009.02.009](https://doi.org/10.1016/j.jeconom.2009.02.009)
