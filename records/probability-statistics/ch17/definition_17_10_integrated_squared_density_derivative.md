[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Definition (17.10 integrated squared density derivative)

**Depends on:** none

**Statement.**
Consider the general problem of estimation of $S _ {m}=\int _ {-\infty}^{\infty}\left(f^{(m)}(x)\right)^{2} d x$ for some integer $m \geq 0$.

**Note (addendum).** Mathematical completion: Well-posedness requires $f$ to belong to the Sobolev space $H^m(ℝ) = W^{m,2}(ℝ)$ (Tsybakov (2009, Definition 1.5)): for $m = 0$, $f^{(0)} = f \in L^2(ℝ)$ with $S _ 0 = R(f)$; for $m \ge 1$, $f, f', \dots, f^{(m-1)}$ are locally absolutely continuous on $ℝ$ and $f^{(m)} \in L^2(ℝ)$ (so $S _ 2 = R(f''){}$). For every probability density $f \in H^m(ℝ)$, strict positivity $S _ m \gt 0$ holds: if $S _ m = 0$, then $f^{(m)} = 0$ Lebesgue-a.e., which by $m$ applications of `Theorem A.20` implies that $f$ is a polynomial of degree at most $m - 1$ on $ℝ$, incompatible with $f \ge 0$ and $\int _ {-\infty}^\infty f(x)\thinspace dx = 1$.

**Note.** Section 17.10 Sheather-Jones Bandwidth. Source passage: Ch_17/Ch_17.md, lines 420-420; manuscript p. 347.

**Note (references).** (1) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)
