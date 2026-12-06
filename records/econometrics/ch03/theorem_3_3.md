[Econometrics: records](../README.md) / [`ch03`](README.md)

### Theorem 3.3

**Depends on:** Definition (3.11 projection and hat matrix), Result (3.11 projection fixes the regressor space), Theorem A.4, Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)

**Regime.** Deterministic n by k design with n at least k and the inverse appearing in the displayed projection.

**Delivers.** Symmetry, idempotence, trace, eigenvalue multiplicities and rank of the projection matrix.

**Statement.**
**Theorem 3.3** The projection matrix $𝑷=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$ for any $n \times k 𝑿$ with $n \geq$ $k$ has the following algebraic properties.

1. $𝑷$ is symmetric $\left(𝑷^{\prime}=𝑷\right)$.
2. $𝑷$ is idempotent $(𝑷 𝑷=𝑷)$.
3. $\mathop{\mathrm{tr}}\nolimits 𝑷=k$.
4. The eigenvalues of $𝑷$ are 1 and 0.
5. $𝑷$ has $k$ eigenvalues equalling 1 and $n-k$ equalling 0.
6. $\mathop{\mathrm{rank}}\nolimits(𝑷)=k$.

**Proof.**
We close this section by proving the claims in Theorem 3.3. Part 1 holds because

$$
    \begin{aligned}
    𝑷^{\prime} & =\left(𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}\right)^{\prime} \cr
    & =\left(𝑿^{\prime}\right)^{\prime}\left(\left(𝑿^{\prime} 𝑿\right)^{-1}\right)^{\prime}(𝑿)^{\prime} \cr
    & =𝑿\left(\left(𝑿^{\prime} 𝑿\right)^{\prime}\right)^{-1} 𝑿^{\prime} \cr
    & =𝑿\left((𝑿)^{\prime}\left(𝑿^{\prime}\right)^{\prime}\right)^{-1} 𝑿^{\prime}=𝑷 .
    \end{aligned}
$$

To establish part 2, the fact that $𝑷 𝑿=𝑿$ implies that

$$
    𝑷 𝑷=𝑷 𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}=𝑷
$$

as claimed. For part 3,

$$
    \mathop{\mathrm{tr}}\nolimits 𝑷=\mathop{\mathrm{tr}}\nolimits\left(𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}\right)=\mathop{\mathrm{tr}}\nolimits\left(\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿\right)=\mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {k}\right)=k .
$$

See Appendix A.5 for definition and properties of the trace operator.

Appendix A.11 shows that part 4 holds for any idempotent matrix. For part 5, since $\mathop{\mathrm{tr}}\nolimits 𝑷$ equals the sum of the $n$ eigenvalues and $\mathop{\mathrm{tr}}\nolimits 𝑷=k$ by part 3, it follows that there are $k$ eigenvalues equalling 1 and the remainder $n-k$ equalling 0.

For part 6, observe that $𝑷$ is positive semi-definite because its eigenvalues are all non-negative. By Theorem A.4.5 its rank equals the number of positive eigenvalues, which is $k$ as claimed.

**Note (addendum).** Mathematical completion (full-rank hypothesis, $n = k$ eigenvalue boundary case, and self-contained proofs of Parts 4–6): Two hypotheses/refinements are needed for Lean-4 exactness: (i) $n \ge k \ge 1$ alone does not make $(𝑿^{\prime}𝑿)^{-1}$ exist—one must assume full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (counterexample: $n = 2, k = 1, 𝑿 = (0, 0)^{\prime}$ satisfies $n \ge k$ yet $𝑿^{\prime}𝑿 = 0$ is singular); (ii) in Part 4, every eigenvalue $\lambda$ of $𝑷$ lies in ${\lbrace0, 1\rbrace}$, **but** at the square full-rank boundary $n = k$, $𝑷 = 𝑿𝑿^{-1}(𝑿^{\prime})^{-1}𝑿^{\prime} = 𝑰 _ {n}$ has eigenvalue ${1}$ of multiplicity $n$ and **no** eigenvalue equal to ${0}$ (so ${0}$ is an eigenvalue of $𝑷$ if and only if $n \gt k$, consistent with Part 5's count $n - k$). Self-contained proofs of Parts 4–6 (Horn and Johnson (2012, Problem 1.1.P5); Magnus and Neudecker (2019, Theorem 1.21)): for Part 4, if $𝑷v = \lambda v$ with $v \ne 𝟎 _ {n}$, Part 2 gives $\lambda v = 𝑷v = 𝑷^{2}v = \lambda 𝑷v = \lambda^{2}v$, so $\lambda(\lambda - 1)v = 𝟎 _ {n}$ and $v \ne 𝟎 _ {n}$ force ${\lambda \in \lbrace0, 1\rbrace}$; for Part 5, since $𝑷$ is real symmetric (Part 1), `Theorem A.3` gives $𝑷 = 𝑯\boldsymbol{\Lambda}𝑯^{\prime}$ with orthogonal $𝑯 \in ℝ^{n \times n}$ and diagonal $\boldsymbol{\Lambda} = \mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, \dots, \lambda _ {n})$ where $\lambda _ {i} \in \lbrace0, 1\rbrace$ by Part 4, so the multiplicity $m$ of eigenvalue ${1}$ equals $\sum _ {i=1}^{n}\lambda _ {i} = \mathop{\mathrm{tr}}\nolimits(𝑷) = k$ (Part 3 and item 2 of `Theorem A.2`), leaving $n - k$ eigenvalues equal to ${0}$; for Part 6, `Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)` and item 5 of `Theorem A.4` give $𝑷 \ge 0$ and $\mathop{\mathrm{rank}}\nolimits(𝑷) = \mathop{\mathrm{rank}}\nolimits(\boldsymbol{\Lambda}) = k$ (or directly without eigenvalues: $𝑷v = 𝑿((𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}v) \implies \mathop{\mathrm{col}}\nolimits(𝑷) \subseteq \mathop{\mathrm{col}}\nolimits(𝑿)$, while $𝑷𝑿 = 𝑿 \implies \mathop{\mathrm{col}}\nolimits(𝑿) \subseteq \mathop{\mathrm{col}}\nolimits(𝑷)$, so $\mathop{\mathrm{col}}\nolimits(𝑷) = \mathop{\mathrm{col}}\nolimits(𝑿)$ and $\mathop{\mathrm{rank}}\nolimits(𝑷) = \mathop{\mathrm{rank}}\nolimits(𝑿) = k$).

**Note.** Section 3.11 proves all six items in order immediately following the box. Section 3.11 Projection Matrix. Source passage: Ch_03/Ch_03.md, lines 575-582; proof lines 584-611; manuscript p. 74.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L620-L642)
