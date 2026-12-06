[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition A.18

**Depends on:** Definition A.1, Definition A.5

**Statement.**
**Definition A.18** The **Riemann-Stieltijes** integral of $g(x)$ with respect to $f(x)$ over $[a, b]$ is

$$
    \int _ {a}^{b} g(x) d f(x)=\lim _ {N \rightarrow \infty} \sum _ {j=0}^{N-1} g\left(a+\frac{j}{N}(b-a)\right)\left(f\left(a+\frac{j+1}{N}(b-a)\right)-f\left(a+\frac{j}{N}(b-a)\right)\right) .
$$

The sum on the right is a weighted sum of the area of the rectangles weighted by the change in the function $f$.

**Note (addendum).** Mathematical completion: As in `Definition A.17`, true Riemann–Stieltjes integrability on $[a, b]$ (Rudin (1976, Definition 6.1)) requires convergence of $\sum _ {j=0}^{m-1} g(t _ {j})(f(x _ {j+1}) - f(x _ {j}))$ to a common finite limit across all tagged partitions $a = x _ {0} \lt \cdots \lt x _ {m} = b$ with $t _ {j} \in [x _ {j}, x _ {j+1}]$ as $\max _ {j}(x _ {j+1} - x _ {j}) \to 0$. Existence fails if $g$ and $f$ share a discontinuity point (for $g = f = \mathbb{1} _ {[1/2, 1]}$ on $[0, 1]$, left-endpoint tags $t _ {j} = x _ {j}$ give ${0}$ while right-endpoint tags $t _ {j} = x _ {j+1}$ give ${1}$); a standard sufficient condition is that $g$ is continuous on $[a, b]$ and $f$ has bounded variation on $[a, b]$ ($\sup \sum _ {j} \vert f(x _ {j+1}) - f(x _ {j})\vert \lt \infty$, decomposing $f = f _ {1} - f _ {2}$ as a difference of two non-decreasing functions via Jordan's theorem, Bass (2024, Lemma 14.10) and Davidson (1994, Theorem 2.20); Rudin (1976, Theorem 6.8)). In probability theory (`Definition 2.11`), when $f = F$ is a right-continuous non-decreasing cumulative distribution function (`Theorem 2.2`) that may have jump atoms and $g$ is Borel measurable (such as $g = \mathbb{1} _ {(-\infty, c]}$), $\int _ {-\infty}^{\infty} g(x)\thinspace dF(x)$ is defined as the **Lebesgue–Stieltjes integral** $\int _ {ℝ} g\thinspace d\mu _ {F}$ (`StieltjesFunction.measure` in `Mathlib`; Bass (2024, Section 5.3) and Davidson (1994, Example 4.2)) with respect to the unique Borel probability measure $\mu _ {F}$ satisfying $\mu _ {F}((u, v]) = F(v) - F(u)$.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 233-239; manuscript p. 376.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
