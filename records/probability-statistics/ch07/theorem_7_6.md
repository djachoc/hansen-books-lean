[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.6

**Depends on:** Theorem 7.4, Definition (7.9 vector sample mean), Definition (7.9 vector convergence in probability)

**Regime.** i.i.d. finite-dimensional random vectors with integrable norm.

**Delivers.** Convergence in probability of the vector sample mean to its expectation.

**Statement.**
**Theorem 7.6 WLLN for random vectors**. If $X _ {i} \in ℝ^{m}$ are independent and identically distributed and $𝔼\Vert X\Vert\lt\infty$, then as $n \rightarrow \infty$,

$$
    \bar{X} _ {n}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} \underset{p}{\longrightarrow} 𝔼[X] .
$$

**Proof.**
Convergence in probability of a vector is defined as convergence in probability of all elements in the vector. Thus $\bar{X} _ {n} \xrightarrow[p]{ } \mu$ if and only if $\bar{X} _ {n, j} \xrightarrow[p]{ } \mu _ {j}$ for $j=1, \ldots, m$.
Since the latter holds if $𝔼\left\vert X _ {j}\right\vert\lt\infty$ for $j=1, \ldots, m$, or equivalently $𝔼\Vert X\Vert\lt\infty$, we can state this formally.

**Note (addendum).** Mathematical completion: Fix $m \ge 1$ and equip $ℝ^{m}$ with the Euclidean norm $\Vert x\Vert = (\sum _ {j=1}^{m} x _ {j}^{2})^{1/2}$. For every $x \in ℝ^{m}$ and $k \in \lbrace1, \dots, m\rbrace$, $\vert x _ {k}\vert \le \Vert x\Vert \le \sum _ {j=1}^{m} \vert x _ {j}\vert$ (since $(\sum _ {j=1}^{m} \vert x _ {j}\vert)^{2} = \Vert x\Vert^{2} + \sum _ {j \ne \ell} \vert x _ {j}\vert\thinspace\vert x _ {\ell}\vert \ge \Vert x\Vert^{2}$), so taking expectations proves the stated equivalence $𝔼\Vert X\Vert \lt \infty \iff 𝔼\vert X _ {j}\vert \lt \infty$ for all $j = 1, \dots, m$. Because each coordinate projection $\pi _ {j}(x) = x _ {j}$ is continuous (hence Borel-measurable), $(X _ {i,j}) _ {i \ge 1}$ are i.i.d. real random variables with $𝔼\vert X _ {1,j}\vert \lt \infty$, so `Theorem 7.4` gives $\bar{X} _ {n,j} \xrightarrow{p} 𝔼[X _ {1,j}]$ for each $j = 1, \dots, m$, yielding $\bar{X} _ {n} \xrightarrow{p} 𝔼[X]$ both componentwise and in Euclidean norm via `Definition (7.9 vector convergence in probability)` (companion `hansen_2022_econometrics :: Theorem 6.1`).

**Note.** The paragraph immediately before the theorem uses the definition of vector convergence and the scalar WLLN component by component. Section 7.9 Vector-Valued Moments. Source passage: Ch_07/Ch_07.md, lines 260-264; proof lines 257-258; manuscript p. 155.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L495-L515). Also: [`theorem_7_6_coord_iff`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L485-L493)
