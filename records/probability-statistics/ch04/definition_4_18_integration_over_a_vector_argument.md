[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition (4.18 integration over a vector argument)

**Depends on:** Definition (4.18 column vector notation)

**Statement.**
When integrating over $ℝ^{m}$ it is convenient to use the following notation. If $f(x)=f\left(x _ {1}, \ldots, x _ {m}\right)$, write

$$
    \int f(x) d x=\int \cdots \int f\left(x _ {1}, \ldots, x _ {m}\right) d x _ {1} \cdots d x _ {m} .
$$

Thus an integral with respect to a vector argument $d x$ is short-hand for an $m$-fold integral. The notation on the left is more compact and easier to read. We use the notation on the right when we want to be specific about the arguments.

**Note (addendum).** Mathematical completion: In measure theory, $\int _ {ℝ^{m}} f(x)\thinspace dx$ denotes integration with respect to $m$-dimensional Lebesgue product measure $\lambda _ {m} = \lambda _ {1}^{\otimes m}$ (Bass (2024, Definition (n-dimensional Lebesgue measure))); for a Borel-measurable function $f : ℝ^{m} \to ℝ$, equality with the $m$-fold iterated integral $\int _ {-\infty}^{\infty}\cdots\int _ {-\infty}^{\infty} f(x _ {1}, \ldots, x _ {m})\thinspace dx _ {1}\cdots dx _ {m}$ (in any coordinate permutation) holds whenever $f \ge 0$ on $ℝ^{m}$ (by Tonelli's theorem) or $\int _ {ℝ^{m}} \vert f(x)\vert\thinspace dx \lt \infty$ (by Fubini's theorem; `Theorem A.23`, Bass (2024, Theorem 11.3)).

**Note.** Section 4.18 Vector Notation. Source passage: Ch_04/Ch_04.md, lines 1084-1090; manuscript p. 100.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
