[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition 28.4

**Depends on:** none

**Statement.**
**Definition 28.4 Probability Simplex.** The set $𝒮 \subset ℝ^{M}$ of vectors such that $\sum _ {m=1}^{M} w _ {m}=1$ and $w _ {i} \geq 1$ for $i=1, \ldots, M$.

**Note (printed slip).** The statement prints $w _ i \geq 1$ for $i=1,\ldots,M$ alongside $\sum _ {m=1}^M w _ m=1$, which would make $𝒮$ empty whenever $M\geq 2$; read $w _ m \geq 0$ for $m=1,\ldots,M$ (non-negative weights summing to one).

**Note (addendum).** Mathematical completion: With $w _ {i} \ge 1$ corrected to $w _ {m} \ge 0$ ($m = 1, \dots, M$, $M \ge 1$) per the printed-slip note, the probability simplex $𝒮 = \lbrace w \in ℝ^{M} : \sum _ {m=1}^{M}w _ {m} = 1,\thinspace w _ {m} \ge 0 \text{ for all } m\rbrace$ is nonempty, convex, and compact in $ℝ^{M}$ (closed and bounded in $[0, 1]^{M}$), equals the convex hull $\mathop{\mathrm{conv}}\nolimits\lbrace e _ {1}, \dots, e _ {M}\rbrace$ of the $M$ standard basis vectors (its extreme points, corresponding to pure model selection), and is affinely homeomorphic to the $(M - 1)$-dimensional unit simplex $\lbrace w _ {1:M-1} \in ℝ _ {+}^{M-1} : \sum _ {m=1}^{M-1}w _ {m} \le 1\rbrace$ via $w _ {M} = 1 - \sum _ {m=1}^{M-1}w _ {m}$.

**Note.** Section 28.26 Model Averaging. Source passage: Ch_28/Ch_28.md, lines 1234-1234; manuscript p. 905.
