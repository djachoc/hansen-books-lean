[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.19

**Depends on:** Definition 2.14, Definition 2.13

**Statement.**
**Definition 2.19** For $m\gt1$ the $m^{t h}$ **central moment** of $X$ is $\mu _ {m}=𝔼\left[(X-𝔼[X])^{m}\right]$.

**Note (addendum).** Mathematical completion: For a general non-degenerate real-valued random variable $X$, $X - 𝔼[X]$ takes strictly negative values with positive probability (since $X - 𝔼[X] \ge 0$ $ℙ$-a.s. with $𝔼[X - 𝔼[X]] = 0$ would force $X = 𝔼[X]$ $ℙ$-a.s. by Bass (2024, Proposition 8.1)), so $\text{'}m \gt 1$' must be restricted to *integers* $m \in \lbrace2, 3, \ldots\rbrace$ in order for $(X - 𝔼[X])^{m}$ to be real-valued! In addition, $\mu _ {m}$ requires $𝔼\vert X\vert \lt \infty$ (so $\mu _ {1} := 𝔼[X] \in ℝ$ exists) and is finite iff $𝔼\vert X\vert^{m} \lt \infty$ (by Theorem 2.14, $\vert X - \mu _ {1}\vert^{m} \le 2^{m-1}(\vert X\vert^{m} + \vert\mu _ {1}\vert^{m})$ and $\vert X\vert^{m} \le 2^{m-1}(\vert X - \mu _ {1}\vert^{m} + \vert\mu _ {1}\vert^{m}){}$), in which case Theorem 1.11 gives $\mu _ {m} = \sum _ {k=0}^{m}\binom{m}{k}(-\mu _ {1})^{m-k}\mu' _ {k}$ (in particular $\mu _ {3} = \mu' _ {3} - 3\mu' _ {2}\mu _ {1} + 2\mu _ {1}^{3}$ and $\mu _ {4} = \mu' _ {4} - 4\mu' _ {3}\mu _ {1} + 6\mu' _ {2}\mu _ {1}^{2} - 3\mu _ {1}^{4}$).

**Note.** Section 2.17 Moments. Source passage: Ch_02/Ch_02.md, lines 824-824; manuscript p. 42.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
