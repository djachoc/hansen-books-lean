[Econometrics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.4

**Depends on:** Definition (2.8 CEF error), Theorem 2.1, Theorem 2.3, Exercise 2.3, Result (Minkowski's Inequality B.34), Result (Conditional Expectation Inequality B.29)

**Regime.** Population CEF error of integrable Y, an r-th absolute moment for the moment bound (r ≥ 1), and an integrable product for orthogonality.

**Delivers.** Zero conditional and unconditional means, inheritance of the absolute moment, and orthogonality to functions of the regressors.

**Statement.**
**Theorem 2.4 Properties of the CEF error**
If $𝔼\vert Y\vert\lt\infty$ then

1. $𝔼[e \mid X]=0$.
2. $𝔼[e]=0$.
3. If $𝔼\vert Y\vert^{r}\lt\infty$ for $r \geq 1$ then $𝔼\vert e\vert^{r}\lt\infty$.
4. For any function $h(x)$ such that $𝔼\vert h(X) e\vert\lt\infty$ then $𝔼[h(X) e]=0$.

**Referenced equations:**

$$
    \left(𝔼\Vert X+Y\Vert^{p}\right)^{1 / p} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}+\left(𝔼\Vert Y\Vert^{p}\right)^{1 / p} . \qquad (\text{B.34})
$$

$$
    𝔼\vert 𝔼(Y \mid X)\vert^{r} \leq 𝔼\vert Y\vert^{r}\lt\infty . \qquad (\text{B.29})
$$

**Proof.**
A key property of the CEF error is that it has a conditional expectation of zero. To see this, by the linearity of expectations, the definition $m(X)=𝔼[Y \mid X]$, and the Conditioning Theorem

$$
    \begin{aligned}
    𝔼[e \mid X] & =𝔼[(Y-m(X)) \mid X] \cr
    & =𝔼[Y \mid X]-𝔼[m(X) \mid X] \cr
    & =m(X)-m(X)=0 .
    \end{aligned}
$$

This fact can be combined with the law of iterated expectations to show that the unconditional expectation is also zero.

$$
    𝔼[e]=𝔼[𝔼[e \mid X]]=𝔼[0]=0 .
$$

**Proof of Theorem 2.4** Applying Minkowski's inequality (B.34) to $e=Y-m(X)$,

$$
    \left(𝔼\vert e\vert^{r}\right)^{1 / r}=\left(𝔼\vert Y-m(X)\vert^{r}\right)^{1 / r} \leq\left(𝔼\vert Y\vert^{r}\right)^{1 / r}+\left(𝔼\vert m(X)\vert^{r}\right)^{1 / r}\lt\infty,
$$

where the two parts on the right-hand-side are finite because $𝔼\vert Y\vert^{r}\lt\infty$ by assumption and $𝔼\vert m(X)\vert^{r}\lt$ $\infty$ by the conditional expectation inequality (B.29). The fact that $\left(𝔼\vert e\vert^{r}\right)^{1 / r}\lt\infty$ implies $𝔼\vert e\vert^{r}\lt\infty$.

**Note (addendum).** Mathematical completion (measure-theoretic rigor and omitted proof of part 4): Assume $Y \in L^{1}(\Omega, ℱ, ℙ)$ ($𝔼\vert Y\vert \lt \infty$) and $X : \Omega \to ℝ^{k}$ is measurable: (1) Because $𝔼\vert m(X)\vert \le 𝔼\vert Y\vert \lt \infty$ (`Result (Conditional Expectation Inequality B.29)` at $r = 1$), $e = Y - m(X) \in L^{1}(ℙ)$, and applying `Theorem 2.3` with $g(X) = m(X)$ and constant $1 \in L^{1}(ℙ)$ ($𝔼\vert m(X) \cdot 1\vert \lt \infty$) gives $𝔼[m(X) \mid X] = m(X)$ $ℙ$-a.s. (Davidson (1994, Theorem 10.9)), so part 1 holds $ℙ$-almost surely: $𝔼[e \mid X] = 𝔼[Y \mid X] - 𝔼[m(X) \mid X] = 0$ $ℙ$-a.s. (2) Applying `Theorem 2.1` to $e \in L^{1}(ℙ)$ gives $𝔼[e] = 𝔼[𝔼[e \mid X]] = 0$. (3) In part 3 ($r \ge 1$), $(𝔼\vert e\vert^{r})^{1/r} \le (𝔼\vert Y\vert^{r})^{1/r} + (𝔼\vert m(X)\vert^{r})^{1/r} \le 2(𝔼\vert Y\vert^{r})^{1/r} \lt \infty$, giving the explicit norm bound $𝔼\vert e\vert^{r} \le 2^{r}𝔼\vert Y\vert^{r}$ (note $r \ge 1$ is required for `Result (Minkowski's Inequality B.34)` and `Result (Conditional Expectation Inequality B.29)`). (4) *Self-contained proof of part 4* (avoiding `Exercise 2.3`): Assume $h : ℝ^{k} \to ℝ$ is Borel-measurable with $𝔼\vert h(X)e\vert \lt \infty$. Since $𝔼\vert e\vert \le 2𝔼\vert Y\vert \lt \infty$ and $𝔼\vert h(X)e\vert \lt \infty$, the general measure-theoretic Conditioning Theorem (`Theorem 2.3` applied to $(e, h(X)){}$) yields $𝔼[h(X)e \mid X] = h(X)𝔼[e \mid X] = h(X) \cdot 0 = 0$ $ℙ$-almost surely, and applying `Theorem 2.1` to $h(X)e \in L^{1}(ℙ)$ gives $𝔼[h(X)e] = 𝔼[𝔼[h(X)e \mid X]] = 0$ (extending componentwise to vector-valued Borel $h : ℝ^{k} \to ℝ^{m}$ with $𝔼\Vert h(X)e\Vert \lt \infty$). Notice the sharp contrast with linear projection error $e _ {\mathrm{proj}} = Y - X^{\prime}\beta$ (`Theorem 2.9` part 4): CEF error orthogonality holds for *every* Borel transformation $h(X)$ with $h(X)e \in L^{1}(ℙ)$, whereas linear projection error satisfies $𝔼[Xe _ {\mathrm{proj}}] = 0$ only on the finite-dimensional linear span of $X$.

**Note.** Section 2.8 establishes parts 1 and 2 before the box. The proof in Section 2.33 establishes part 3. The book defers part 4 to Exercise 2.3, which is marked UNVERIFIED (an exercise posed without a solution). Section 2.8 CEF Error. Source passage: Ch_02/Ch_02.md, lines 421-427; proof lines 403-417, 1951-1957; manuscript p. 22.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L190-L237). Also: [`theorem_2_4_eLpNorm_le`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L689-L703)
