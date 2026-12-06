[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Eigenvalue Product Inequality B.21)

**Depends on:** none

**Regime.** deterministic; m x m real symmetric positive semi-definite matrices A >= 0 and B >= 0

**Delivers.** reality of eigenvalues of AB and two-sided bounds between products of extreme eigenvalues

**Statement.**
**Eigenvalue Product Inequality**. For any $m \times m$ real symmetric matrices $𝑨 \geq 0$ and $𝑩 \geq 0$, the eigenvalues $\lambda _ {\ell}(𝑨𝑩)$ are real and satisfy

$$
    \lambda _ {\mathrm{min}}(𝑨) \lambda _ {\mathrm{min}}(𝑩) \leq \lambda _ {\ell}(𝑨 𝑩) \leq \lambda _ {\mathrm{max}}(𝑨) \lambda _ {\mathrm{max}}(𝑩) . \qquad (\text{B.21})
$$

(Zhang and Zhang, 2006, Corollary 11).

**Proof.** Not proved in source. The book cites (Zhang and Zhang, 2006, Corollary 11).

**Note (addendum).** Mathematical completion (omitted proof of PSD eigenvalue product inequality): Assume $m \ge 1$ and symmetric positive semidefinite matrices $𝑨, 𝑩 \in ℝ^{m \times m}$ ($𝑨 \ge 0, 𝑩 \ge 0$; cf. Zhang and Zhang (2006, Corollary 11) and Horn and Johnson (2012, Corollary 7.6.2)). Positive semidefiniteness cannot be dropped from either factor: for $𝑨 = \mathop{\mathrm{diag}}\nolimits(1, 0) \ge 0$ and symmetric $𝑩 = \mathop{\mathrm{diag}}\nolimits(-1, 1)$ (or with the two roles swapped), $𝑨𝑩 = \mathop{\mathrm{diag}}\nolimits(-1, 0)$ has the eigenvalue $-1 \lt 0 = \lambda _ {\min}(𝑨)\lambda _ {\min}(𝑩)$, although one positive semidefinite factor still keeps every eigenvalue real (the proof below uses only $𝑨 \ge 0$ and the symmetry of $𝑩$ for that); if neither factor is positive semidefinite, even reality can fail: on $ℝ^{2 \times 2}$ with standard basis $𝒆 _ {1}, 𝒆 _ {2}$, symmetric $𝑨 = 𝒆 _ {1}𝒆 _ {2}^{\prime} + 𝒆 _ {2}𝒆 _ {1}^{\prime}$ and symmetric $𝑩 = \mathop{\mathrm{diag}}\nolimits(1, -1)$ yield $𝑨𝑩 = -𝒆 _ {1}𝒆 _ {2}^{\prime} + 𝒆 _ {2}𝒆 _ {1}^{\prime}$, whose characteristic polynomial $\lambda^{2} + 1$ has nonreal eigenvalues $\pm i \notin ℝ$. *Proof*: By `Theorem A.3` and `Theorem A.4`, write $𝑨 = 𝑸\boldsymbol{\Lambda}𝑸^{\prime}$ ($𝑸$ orthogonal, $\boldsymbol{\Lambda} = \mathop{\mathrm{diag}}\nolimits(\lambda _ {1}(𝑨), \dots, \lambda _ {m}(𝑨))$ with $\lambda _ {j}(𝑨) \ge 0$) and form the symmetric PSD square root $𝑨^{1/2} := 𝑸\boldsymbol{\Lambda}^{1/2}𝑸^{\prime} \ge 0$ satisfying $(𝑨^{1/2})^{2} = 𝑨$, $\lambda _ {\min}(𝑨^{1/2}) = \lambda _ {\min}(𝑨)^{1/2}$, and $\lambda _ {\max}(𝑨^{1/2}) = \lambda _ {\max}(𝑨)^{1/2}$. Set $𝑴 := 𝑨^{1/2}𝑩𝑨^{1/2}$, which is symmetric and positive semidefinite ($𝒙^{\prime}𝑴𝒙 = (𝑨^{1/2}𝒙)^{\prime}𝑩(𝑨^{1/2}𝒙) \ge 0$) and hence has real nonnegative eigenvalues. By Sylvester's determinant identity (`Theorem A.2` part 4; for ${\mu \ne 0}$, $\det(\mu 𝑰 _ {m} - 𝑨^{1/2}(𝑨^{1/2}𝑩)) = \mu^{m}\det(𝑰 _ {m} - \mu^{-1}𝑨^{1/2}(𝑨^{1/2}𝑩)) = \mu^{m}\det(𝑰 _ {m} - \mu^{-1}(𝑨^{1/2}𝑩)𝑨^{1/2}) = \det(\mu 𝑰 _ {m} - 𝑴)$, extending to $\mu = 0$ by polynomial continuity), $𝑨𝑩$ and $𝑴$ have identical characteristic polynomials and therefore identical real nonnegative eigenvalues $\lambda _ {\ell}(𝑨𝑩) = \lambda _ {\ell}(𝑴) \ge 0$ ($1 \le \ell \le m$). For any unit vector $𝒙 \in ℝ^{m}$ ($\Vert 𝒙\Vert = 1$), put $𝒚 := 𝑨^{1/2}𝒙$; applying `Result (Quadratic Inequality B.18)` (Rayleigh–Ritz, Horn and Johnson (2012, Theorem 4.2.2)) first to $𝑨$ gives $\lambda _ {\min}(𝑨) \le \Vert 𝒚\Vert^{2} = 𝒙^{\prime}𝑨𝒙 \le \lambda _ {\max}(𝑨)$ and then to $𝑩$ (using $\lambda _ {\min}(𝑩) \ge 0$ and $\lambda _ {\max}(𝑩) \ge 0$) gives $\lambda _ {\min}(𝑨)\lambda _ {\min}(𝑩) \le \lambda _ {\min}(𝑩)\Vert 𝒚\Vert^{2} \le 𝒙^{\prime}𝑴𝒙 = 𝒚^{\prime}𝑩𝒚 \le \lambda _ {\max}(𝑩)\Vert 𝒚\Vert^{2} \le \lambda _ {\max}(𝑨)\lambda _ {\max}(𝑩)$. Since $\lambda _ {\min}(𝑴) = \min _ {\Vert 𝒙\Vert=1} 𝒙^{\prime}𝑴𝒙$ and $\lambda _ {\max}(𝑴) = \max _ {\Vert 𝒙\Vert=1} 𝒙^{\prime}𝑴𝒙$, every eigenvalue $\lambda _ {\ell}(𝑨𝑩) = \lambda _ {\ell}(𝑴)$ satisfies (B.21) (moreover, Ostrowski's theorem in Horn and Johnson (2012, Corollary 4.5.11) refines this individually to $\lambda _ {\min}(𝑨)\lambda _ {\ell}(𝑩) \le \lambda _ {\ell}(𝑨𝑩) \le \lambda _ {\max}(𝑨)\lambda _ {\ell}(𝑩)$ for ordered eigenvalues).

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 137-143; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Horn, Roger A. and Charles R. Johnson (2012): *Matrix Analysis*, Second Edition, Cambridge University Press. · [DOI 10.1017/cbo9781139020411](https://doi.org/10.1017/cbo9781139020411) (3) Zhang, Fuzhen and Qingling Zhang (2006): “Eigenvalue inequalities for matrix product,” *IEEE Transactions on Automatic Control*, 51, 1506-1509. · [DOI 10.1109/tac.2006.880787](https://doi.org/10.1109/tac.2006.880787)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1085-L1201)
