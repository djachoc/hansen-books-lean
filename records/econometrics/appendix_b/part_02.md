[Econometrics: records](../README.md) / [`appendix_b`](../appendix_b.md) / part 2 of 5

### Result (Trace Inequality B.17)

**Depends on:** Theorem A.3

**Regime.** deterministic; m x m symmetric matrix A and positive semi-definite m x m matrix B >= 0

**Delivers.** upper bound tr(AB) <= &#124;&#124;A&#124;&#124; tr(B)

**Statement.**
**Trace Inequality**. For any $m \times m$ matrices $𝑨$ and $𝑩$ such that $𝑨$ is symmetric and $𝑩 \geq 0$,

$$
    \mathop{\mathrm{tr}}\nolimits(𝑨 𝑩) \leq\Vert 𝑨\Vert \mathop{\mathrm{tr}}\nolimits(𝑩) . \qquad (\text{B.17})
$$

**Proof.**
**Proof of Trace Inequality (B.17)**. By the spectral decomposition for symmetric matices, $𝑨=𝑯 \Lambda 𝑯^{\prime}$ where $\Lambda$ has the eigenvalues $\lambda _ {j}$ of $𝑨$ on its diagonal and $𝑯$ is orthonormal. Define $𝑪=𝑯^{\prime} 𝑩 𝑯$ which has non-negative diagonal elements $C _ {j j}$ because $𝑩$ is positive semi-definite. Then

$$
    \mathop{\mathrm{tr}}\nolimits(𝑨𝑩)=\mathop{\mathrm{tr}}\nolimits(\Lambda 𝑪)=\sum _ {j=1}^{m} \lambda _ {j} C _ {j j} \leq \max _ {j}\left\vert\lambda _ {j}\right\vert \sum _ {j=1}^{m} C _ {j j}=\Vert 𝑨\Vert _ {2} \mathop{\mathrm{tr}}\nolimits(𝑪)
$$

where the inequality uses the fact that $C _ {j j} \geq 0$. Note that

$$
    \mathop{\mathrm{tr}}\nolimits(𝑪)=\mathop{\mathrm{tr}}\nolimits\left(𝑯^{\prime} 𝑩 𝑯\right)=\mathop{\mathrm{tr}}\nolimits\left(𝑯 𝑯^{\prime} 𝑩\right)=\mathop{\mathrm{tr}}\nolimits(𝑩)
$$

because $𝑯$ is orthonormal. Thus $\mathop{\mathrm{tr}}\nolimits(𝑨 𝑩) \leq\Vert 𝑨\Vert _ {2} \mathop{\mathrm{tr}}\nolimits(𝑩)$ as stated.

**Note (addendum).** Mathematical completion: Assume $m \ge 1$, symmetric $𝑨 \in ℝ^{m \times m}$, and symmetric positive semidefinite $𝑩 \in ℝ^{m \times m}$ ($𝑩 \ge 0$). In the printed proof, orthogonality $𝑯^{\prime}𝑯 = 𝑰 _ {m}$ implies $𝑪 = 𝑯^{\prime}𝑩𝑯 \ge 0$, so every diagonal entry satisfies $C _ {jj} = 𝒉 _ {j}^{\prime}𝑩𝒉 _ {j} \ge 0$, justifying multiplication of $\lambda _ {\min}(𝑨) \le \lambda _ {j} \le \lambda _ {\max}(𝑨)$ by $C _ {jj} \ge 0$ to obtain the two-sided bound $\lambda _ {\min}(𝑨)\mathop{\mathrm{tr}}\nolimits(𝑩) \le \mathop{\mathrm{tr}}\nolimits(𝑨𝑩) \le \lambda _ {\max}(𝑨)\mathop{\mathrm{tr}}\nolimits(𝑩)$ and hence $\vert\mathop{\mathrm{tr}}\nolimits(𝑨𝑩)\vert \le \Vert 𝑨\Vert\mathop{\mathrm{tr}}\nolimits(𝑩)$ (sharpened by Ruhe's / von Neumann's eigenvalue trace inequality $\sum _ {j=1}^{m} \lambda _ {j}^{\downarrow}(𝑨)\lambda _ {m+1-j}^{\downarrow}(𝑩) \le \mathop{\mathrm{tr}}\nolimits(𝑨𝑩) \le \sum _ {j=1}^{m} \lambda _ {j}^{\downarrow}(𝑨)\lambda _ {j}^{\downarrow}(𝑩)$ in Horn and Johnson (2012, Theorem 4.3.53)). Positive semidefiniteness of $𝑩$ is essential for (B.17), and symmetry of $𝑨$ is essential only for the bound $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩) \le \lambda _ {\max}(𝑨)\mathop{\mathrm{tr}}\nolimits(𝑩)$: if $𝑩$ is indefinite, $𝑨 = 𝑩 = \mathop{\mathrm{diag}}\nolimits(1, -1)$ gives $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩) = 2 \gt 0 = \lambda _ {\max}(𝑨)\mathop{\mathrm{tr}}\nolimits(𝑩)$; if $𝑨$ is asymmetric, $𝑨 = 𝒆 _ {1}𝒆 _ {2}^{\prime} \in ℝ^{2 \times 2}$ ($\lambda _ {\max}(𝑨) = 0$) and $𝑩 = 𝟏 _ {2}𝟏 _ {2}^{\prime} \ge 0$ ($𝟏 _ {2} = (1, 1)^{\prime}$) give $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩) = 1 \gt 0 = \lambda _ {\max}(𝑨)\mathop{\mathrm{tr}}\nolimits(𝑩)$ (whereas $\vert\mathop{\mathrm{tr}}\nolimits(𝑨𝑩)\vert \le \Vert 𝑨\Vert\mathop{\mathrm{tr}}\nolimits(𝑩)$ still holds for arbitrary square $𝑨$ and symmetric $𝑩 \ge 0$ by spectrally decomposing $𝑩$).

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 113-117; proof lines 475-487; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L788-L811)

---

### Result (Quadratic Inequality B.18)

**Depends on:** Result (Trace Inequality B.17)

**Regime.** deterministic; m x 1 vector b and m x m symmetric matrix A

**Delivers.** quadratic-form bound b'Ab <= &#124;&#124;A&#124;&#124; b'b

**Statement.**
**Quadratic Inequality**. For any $m \times 1$ $𝒃$ and $m \times m$ symmetric matrix $𝑨$,

$$
    𝒃^{\prime} 𝑨 𝒃 \leq\Vert 𝑨\Vert 𝒃^{\prime} 𝒃 . \qquad (\text{B.18})
$$

**Referenced equations:**

$$
    \mathop{\mathrm{tr}}\nolimits(𝑨 𝑩) \leq\Vert 𝑨\Vert \mathop{\mathrm{tr}}\nolimits(𝑩) . \qquad (\text{B.17})
$$

**Proof.**
**Proof of Quadratic Inequality (B.18)**. In the trace inequality (B.17) set $𝑩=𝒃 𝒃^{\prime}$ and note $\mathop{\mathrm{tr}}\nolimits(𝑨 𝑩)=𝒃^{\prime} 𝑨 𝒃$ and $\mathop{\mathrm{tr}}\nolimits(𝑩)=𝒃^{\prime} 𝒃$.

**Note (addendum).** Mathematical completion: Assume $m \ge 1$, symmetric $𝑨 \in ℝ^{m \times m}$, and $𝒃 \in ℝ^{m}$. Applying the same trace argument to $-𝑨$ (or Rayleigh's theorem, Horn and Johnson (2012, Theorem 4.2.2)) gives the two-sided Rayleigh–Ritz sandwich $\lambda _ {\min}(𝑨)\Vert 𝒃\Vert^{2} \le 𝒃^{\prime}𝑨𝒃 \le \lambda _ {\max}(𝑨)\Vert 𝒃\Vert^{2}$ and hence $\vert 𝒃^{\prime}𝑨𝒃\vert \le \Vert 𝑨\Vert\thinspace\Vert 𝒃\Vert^{2}$, with equality at the upper (resp. lower) bound iff $𝒃$ lies in the eigenspace of $𝑨$ for $\lambda _ {\max}(𝑨)$ (resp. $\lambda _ {\min}(𝑨){}$). Symmetry of $𝑨$ is essential for $𝒃^{\prime}𝑨𝒃 \le \lambda _ {\max}(𝑨)𝒃^{\prime}𝒃$ (not for (B.18) itself, since $\vert 𝒃^{\prime}𝑨𝒃\vert \le \Vert 𝑨\Vert\thinspace\Vert 𝒃\Vert^{2}$ for every square $𝑨$): for $𝑨 = 2𝒆 _ {1}𝒆 _ {2}^{\prime} \in ℝ^{2 \times 2}$ ($\lambda _ {\max}(𝑨) = 0$) and $𝒃 = (1, 1)^{\prime}$, $𝒃^{\prime}𝑨𝒃 = 2 \gt 0$ (replace $𝑨$ by $(𝑨 + 𝑨^{\prime})/2$ when $𝑨$ is asymmetric, or use $\vert 𝒙^{\prime}𝑨𝒚\vert \le \Vert 𝑨\Vert\thinspace\Vert 𝒙\Vert\thinspace\Vert 𝒚\Vert$ for rectangular $𝑨 \in ℝ^{m \times k}$).

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 119-123; proof lines 489-489; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L727-L733). Also: [`result_quadratic_inequality_b_18_symmetric_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L744-L786)

---

### Result (Strong Schwarz Matrix Inequality B.19)

**Depends on:** Result (Trace Inequality B.17), Result (Schwarz Matrix Inequality B.15)

**Regime.** deterministic; conformable matrices A and B

**Delivers.** mixed spectral-Frobenius submultiplicative bound &#124;&#124;AB&#124;&#124;\_F <= &#124;&#124;A&#124;&#124; &#124;&#124;B&#124;&#124;\_F

**Statement.**
**Strong Schwarz Matrix Inequality**. For any conformable matrices $𝑨$ and $𝑩$,

$$
    \Vert 𝑨 𝑩\Vert _ {F} \leq\Vert 𝑨\Vert\Vert 𝑩\Vert _ {F} . \qquad (\text{B.19})
$$

**Referenced equations:**

$$
    \Vert 𝑨 𝑩\Vert \leq\Vert 𝑨\Vert\Vert 𝑩\Vert . \qquad (\text{B.15})
$$

$$
    \mathop{\mathrm{tr}}\nolimits(𝑨 𝑩) \leq\Vert 𝑨\Vert \mathop{\mathrm{tr}}\nolimits(𝑩) . \qquad (\text{B.17})
$$

**Proof.**
**Proof of Strong Schwarz Matrix Inequality (B.19)**. By the definition of the Frobenius norm, the property of the trace, the trace inequality (B.17) (noting that both $𝑨^{\prime} 𝑨$ and $𝑩 𝑩^{\prime}$ are symmetric and positive semidefinite), and the Schwarz matrix inequality (B.15)

$$
    \begin{aligned}
    \Vert 𝑨 𝑩\Vert _ {F} & =\left(\mathop{\mathrm{tr}}\nolimits\left(𝑩^{\prime} 𝑨^{\prime} 𝑨 𝑩\right)\right)^{1 / 2} \cr
    & =\left(\mathop{\mathrm{tr}}\nolimits\left(𝑨^{\prime} 𝑨 𝑩 𝑩^{\prime}\right)\right)^{1 / 2} \cr
    & \leq\left(\left\Vert 𝑨^{\prime} 𝑨\right\Vert _ {2} \mathop{\mathrm{tr}}\nolimits\left(𝑩 𝑩^{\prime}\right)\right)^{1 / 2} \cr
    & =\Vert 𝑨\Vert _ {2}\Vert 𝑩\Vert _ {F} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assume $m, k, n \ge 1$, $𝑨 \in ℝ^{m \times k}$, and $𝑩 \in ℝ^{k \times n}$ (the printed statement and proof do not label the dimensions; the argument is valid for all $m, k, n \ge 1$). In the display of the proof, passing from $\lambda _ {\max}(𝑨^{\prime}𝑨)\mathop{\mathrm{tr}}\nolimits(𝑩𝑩^{\prime}) = \Vert 𝑨^{\prime}𝑨\Vert _ {2}\Vert 𝑩\Vert _ {F}^{2}$ to $\Vert 𝑨\Vert _ {2}^{2}\Vert 𝑩\Vert _ {F}^{2}$ uses the exact spectral-norm identity $\Vert 𝑨\Vert _ {2} = (\lambda _ {\max}(𝑨^{\prime}𝑨))^{1/2}$ of `Definition (A.23 spectral norm)` (so $\Vert 𝑨^{\prime}𝑨\Vert _ {2} = \lambda _ {\max}((𝑨^{\prime}𝑨)^{2})^{1/2} = \lambda _ {\max}(𝑨^{\prime}𝑨) = \Vert 𝑨\Vert _ {2}^{2}$, stronger than submultiplicativity (B.15)), together with $𝑩𝑩^{\prime} \ge 0$ and $\mathop{\mathrm{tr}}\nolimits(𝑩𝑩^{\prime}) = \mathop{\mathrm{tr}}\nolimits(𝑩^{\prime}𝑩) = \Vert 𝑩\Vert _ {F}^{2}$. Taking transposes and using $\Vert 𝑴^{\prime}\Vert _ {2} = \Vert 𝑴\Vert _ {2}$ (`Theorem A.2` part 4 on $𝑴^{\prime}𝑴$ vs $𝑴𝑴^{\prime}$) and $\Vert 𝑴^{\prime}\Vert _ {F} = \Vert 𝑴\Vert _ {F}$ also yields the companion right-hand inequality $\Vert{𝑨𝑩}\Vert _ {F} = \Vert 𝑩^{\prime}𝑨^{\prime}\Vert _ {F} \le \Vert 𝑩^{\prime}\Vert _ {2}\Vert 𝑨^{\prime}\Vert _ {F} = \Vert 𝑨\Vert _ {F}\Vert 𝑩\Vert _ {2}$, so $\Vert{𝑨𝑩}\Vert _ {F} \le \min\lbrace\Vert 𝑨\Vert _ {2}\Vert 𝑩\Vert _ {F}, \Vert 𝑨\Vert _ {F}\Vert 𝑩\Vert _ {2}\rbrace$.

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 125-129; proof lines 491-502; manuscript p. 981.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L577-L607). Also: [`result_strong_schwarz_matrix_inequality_opNorm_transpose`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L835-L843), [`result_strong_schwarz_matrix_inequality_right`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L882-L892), [`result_strong_schwarz_matrix_inequality_min`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L894-L902)

---

### Result (Norm Equivalence B.20)

**Depends on:** Result (A.23 equivalence of spectral and Frobenius norms)

**Regime.** deterministic; m x k matrix A of rank r

**Delivers.** equivalence bounds &#124;&#124;A&#124;&#124; <= &#124;&#124;A&#124;&#124;\_F <= sqrt(r) &#124;&#124;A&#124;&#124; between spectral and Frobenius norms

**Statement.**
**Norm Equivalence**. For any $m \times k$ matrix $𝑨$ of rank $r$,

$$
    \Vert 𝑨\Vert \leq\Vert 𝑨\Vert _ {F} \leq \sqrt{r}\Vert 𝑨\Vert . \qquad (\text{B.20})
$$

**Referenced equations:**

$$
    \Vert 𝑨\Vert=\left(\lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2} \leq\left(\sum _ {j=1}^{k} \lambda _ {j}\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\Vert 𝑨\Vert _ {F} . \qquad (\text{A.18})
$$

$$
    \Vert 𝑨\Vert _ {F}=\left(\sum _ {j=1}^{k} \lambda _ {j}\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\left(\sum _ {j=1}^{r} \lambda _ {j}\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2} \leq\left(r \lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\sqrt{r}\Vert 𝑨\Vert . \qquad (\text{A.19})
$$

**Proof.**
**Proof of Norm Equivalence (B.20)**. The first inequality was established in (A.18), and the second in (A.19).

**Note (addendum).** Mathematical completion: Assume $m, k \ge 1$ and $𝑨 \in ℝ^{m \times k}$ with $r := \mathop{\mathrm{rank}}\nolimits(𝑨) \le \min(m, k)$ (when $r = 0$, $𝑨 = 𝟎$ and ${0 \le 0 \le 0}$; Horn and Johnson (2012, Section 5.6)). To make the reference to Appendix A self-contained: $𝑨^{\prime}𝑨 \in ℝ^{k \times k}$ is symmetric positive semidefinite with $\mathop{\mathrm{rank}}\nolimits(𝑨^{\prime}𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨) = r$ (`Theorem A.4` parts 1 and 5, with $\mathop{\mathrm{rank}}\nolimits(𝑨^{\prime}𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨)$ from `Definition (A.6 matrix rank nonsingularity and inverse)`), so its ordered eigenvalues satisfy $\sigma _ {1}^{2} \ge \dots \ge \sigma _ {r}^{2} \gt 0 = \sigma _ {r+1}^{2} = \dots = \sigma _ {k}^{2}$. By `Definition (A.23 spectral norm)` and `Theorem A.2`, $\Vert 𝑨\Vert _ {2}^{2} = \sigma _ {1}^{2} \le \sum _ {j=1}^{r} \sigma _ {j}^{2} = \mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨) = \Vert 𝑨\Vert _ {F}^{2} \le r\sigma _ {1}^{2} = r\Vert 𝑨\Vert _ {2}^{2} \le \min(m, k)\Vert 𝑨\Vert _ {2}^{2}$, and taking square roots yields $\Vert 𝑨\Vert _ {2} \le \Vert 𝑨\Vert _ {F} \le \sqrt{r}\thinspace\Vert 𝑨\Vert _ {2} \le \sqrt{\min(m, k)}\thinspace\Vert 𝑨\Vert _ {2}$ (with left equality iff $r \le 1$, and equality $\Vert 𝑨\Vert _ {F} = \sqrt{r}\thinspace\Vert 𝑨\Vert _ {2}$ iff all $r$ nonzero singular values of $𝑨$ are equal). Note also the exact Kronecker multiplicativity identities $\Vert 𝑨 \otimes 𝑩\Vert _ {2} = \Vert 𝑨\Vert _ {2}\Vert 𝑩\Vert _ {2}$ and $\Vert 𝑨 \otimes 𝑩\Vert _ {F} = \Vert 𝑨\Vert _ {F}\Vert 𝑩\Vert _ {F}$ via `Theorem A.7`.

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 131-135; proof lines 504-504; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L609-L684). Also: [`result_norm_equivalence_b_20_eq_iff_rank_le_one`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L904-L998), [`result_norm_equivalence_b_20_eq_iff_singular_values_eq`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1000-L1081)

---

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

---

### Result (Monotone Probability Inequality B.22)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 1.2

**Regime.** arbitrary probability space; events A and B with A subset B

**Delivers.** monotonicity of probability P[A] <= P[B]

**Statement.**
**Monotone Probability Inequality**. For any events $A$ and $B$ such that $A \subset B$,

$$
    ℙ[A] \leq ℙ[B] . \qquad (\text{B.22})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 1.2.4."

**Note (addendum).** Mathematical completion (omitted proof of probability monotonicity): Let $(\Omega, ℱ, ℙ)$ be a probability space (`MeasureTheory.IsProbabilityMeasure` in `Mathlib`) and assume $A, B \in ℱ$ with $A \subseteq B$ (cf. `hansen_2022_probabilitystatistics :: Theorem 1.2`). *Proof*: Applying countable additivity to $(\varnothing, \varnothing, \dots)$ gives $ℙ[\varnothing] = \sum _ {k=1}^{\infty} ℙ[\varnothing] \in [0, 1]$, forcing $ℙ[\varnothing] = 0$, and padding $(E _ {1}, E _ {2}, \varnothing, \varnothing, \dots)$ yields finite additivity for disjoint measurable sets. Since $A, B \in ℱ$ and $A \subseteq B$, $B \setminus A = B \cap A^{c} \in ℱ$ is disjoint from $A$ with $B = A \cup (B \setminus A)$, so finite additivity and nonnegativity $ℙ[B \setminus A] \ge 0$ give $ℙ[B] = ℙ[A] + ℙ[B \setminus A] \ge ℙ[A]$ (`measure_mono`).

**Note.** Theorem 1.2.4 refers to part 4 of Theorem 1.2 in Probability and Statistics for Economists. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 147-151; manuscript p. 981.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1205-L1210)

---

### Result (Inclusion-Exclusion Principle B.23)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 1.2

**Regime.** arbitrary probability space; arbitrary events A and B

**Delivers.** two-event inclusion-exclusion identity P[A U B] = P[A] + P[B] - P[A intersect B]

**Statement.**
**Inclusion-Exclusion Principle**. For any events $A$ and $B$,

$$
    ℙ[A \cup B]=ℙ[A]+ℙ[B]-ℙ[A \cap B] . \qquad (\text{B.23})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 1.2.5."

**Note (addendum).** Mathematical completion (omitted proof of two-event inclusion–exclusion): Let $(\Omega, ℱ, ℙ)$ be a probability space and assume $A, B \in ℱ$ (`measure_union` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 1.2`). *Proof*: Decompose $A \cup B = A \cup (B \setminus A)$ and $B = (A \cap B) \cup (B \setminus A)$, where $A \cap (B \setminus A) = \varnothing$, $(A \cap B) \cap (B \setminus A) = \varnothing$, and $A \cap B, B \setminus A \in ℱ$. Finite additivity gives $ℙ[A \cup B] = ℙ[A] + ℙ[B \setminus A]$ and $ℙ[B] = ℙ[A \cap B] + ℙ[B \setminus A]$; since all probabilities lie in $[0, 1]$ (finite, avoiding $\infty - \infty$), subtracting $ℙ[B \setminus A] = ℙ[B] - ℙ[A \cap B]$ yields $ℙ[A \cup B] = ℙ[A] + ℙ[B] - ℙ[A \cap B]$.

**Note.** Theorem 1.2.5 refers to part 5 of Theorem 1.2 in Probability and Statistics for Economists. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 153-157; manuscript p. 981.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1212-L1220)

---

### Result (Boole's Inequality (Union Bound) B.24)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 1.2

**Regime.** arbitrary probability space; arbitrary events A and B

**Delivers.** two-event union bound P[A U B] <= P[A] + P[B]

**Statement.**
**Boole's Inequality (Union Bound)**. For any events $A$ and $B$,

$$
    ℙ[A \cup B] \leq ℙ[A]+ℙ[B] . \qquad (\text{B.24})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 1.2.6."

**Note (printed slip).** In Section B.5 the proof heading is misnumbered 'Proof of Boole's Inequality (B.29)'; read '(B.24)'.

**Note (addendum).** Mathematical completion (omitted proof of Boole's union bound): Let $(\Omega, ℱ, ℙ)$ be a probability space and assume $A, B \in ℱ$ (`measure_union_le` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 1.2`). *Proof*: By `Result (Inclusion-Exclusion Principle B.23)` and nonnegativity $ℙ[A \cap B] \ge 0$, $ℙ[A \cup B] = ℙ[A] + ℙ[B] - ℙ[A \cap B] \le ℙ[A] + ℙ[B]$ (with equality iff $ℙ[A \cap B] = 0$). More generally, for any finite or countable sequence $(A _ {j}) _ {j \ge 1}$ in $ℱ$ (used in `Result (Bernstein's Inequality for Vectors B.41)`), disjointifying via $D _ {1} := A _ {1}$ and $D _ {j} := A _ {j} \setminus \bigcup _ {k=1}^{j-1} A _ {k} \subseteq A _ {j}$ gives $\bigcup _ {j} A _ {j} = \bigsqcup _ {j} D _ {j}$ and $ℙ[\bigcup _ {j} A _ {j}] = \sum _ {j} ℙ[D _ {j}] \le \sum _ {j} ℙ[A _ {j}]$ by `Result (Monotone Probability Inequality B.22)`.

**Note.** Theorem 1.2.6 refers to part 6 of Theorem 1.2 in Probability and Statistics for Economists. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 159-163; manuscript p. 981.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1222-L1227). Also: [`result_boole_s_inequality_union_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1229-L1236), [`result_boole_s_inequality_union_iUnion`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1238-L1243), [`result_boole_s_inequality_union_finset`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1245-L1250)

---

### Result (Bonferroni's Inequality B.25)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 1.2

**Regime.** arbitrary probability space; arbitrary events A and B

**Delivers.** lower bound on intersection probability P[A intersect B] >= P[A] + P[B] - 1

**Statement.**
**Bonferroni's Inequality**. For any events $A$ and $B$,

$$
    ℙ[A \cap B] \geq ℙ[A]+ℙ[B]-1 . \qquad (\text{B.25})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 1.2.7."

**Note (addendum).** Mathematical completion (omitted proof of Bonferroni's inequality): Let $(\Omega, ℱ, ℙ)$ be a probability space and assume $A, B \in ℱ$ (cf. `hansen_2022_probabilitystatistics :: Theorem 1.2`). *Proof*: Applying `Result (Monotone Probability Inequality B.22)` to $A \cup B \subseteq \Omega$ gives $ℙ[A \cup B] \le ℙ[\Omega] = 1$, and rearranging `Result (Inclusion-Exclusion Principle B.23)` yields $ℙ[A \cap B] = ℙ[A] + ℙ[B] - ℙ[A \cup B] \ge ℙ[A] + ℙ[B] - 1$ (equivalently, applying `Result (Boole's Inequality (Union Bound) B.24)` to $(A \cap B)^{c} = A^{c} \cup B^{c}$ gives $1 - ℙ[A \cap B] \le (1 - ℙ[A]) + (1 - ℙ[B])$, which extends immediately to $m \ge 1$ events as $ℙ[\bigcap _ {j=1}^{m} A _ {j}] \ge \sum _ {j=1}^{m} ℙ[A _ {j}] - (m - 1){}$).

**Note.** Theorem 1.2.7 refers to part 7 of Theorem 1.2 in Probability and Statistics for Economists. Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 165-169; manuscript p. 982.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1252-L1257). Also: [`result_bonferroni_s_inequality_b_finset`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1259-L1274)

---

### Result (Expectation Equality B.26)

**Depends on:** none

**Regime.** non-negative scalar random variable X in R

**Delivers.** tail-integral representation E[X] = int_0^infty P[X > u] du

**Statement.**
**Expectation Equality**. If $X \in ℝ$ is a non-negative random variable then

$$
    𝔼[X]=\int _ {0}^{\infty} ℙ[X\gt u] d u . \qquad (\text{B.26})
$$

**Proof.**
**Proof of Expectation Equality (B.26)**. Let $F^{\ast}(u)=ℙ[X\gt u]=1-F(u)$ where $F(u)$ is the distribution function. By integration by parts

$$
    𝔼[X]=\int _ {0}^{\infty} u d F(u)=-\int _ {0}^{\infty} u d F^{\ast}(u)=-\left[u F^{\ast}(u)\right] _ {0}^{\infty}+\int _ {0}^{\infty} F^{\ast}(u) d u=\int _ {0}^{\infty} ℙ[X\gt u] d u
$$

as stated.

**Note (addendum).** Mathematical completion (rigorous Tonelli proof for arbitrary nonnegative $X$): Let $X : (\Omega, ℱ, ℙ) \to [0, \infty]$ be Borel measurable (`MeasureTheory.lintegral_eq_lintegral_meas_lt` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Result (9.11 expectation equality)` and Davidson (1994, Theorem 9.14)). The printed integration-by-parts argument implicitly assumes $𝔼[X] \lt \infty$ (if $𝔼[X] = \infty$, the boundary term $Mℙ[X \gt M]$ need not vanish as $M \to \infty$, e.g., $F^{\ast}(u) = u^{-1}$ on $[1, \infty)$ has $uF^{\ast}(u) \equiv 1 \not\to 0$; even when $𝔼[X] \lt \infty$, one must truncate to $[0, M]$ and use $0 \le Mℙ[X \gt M] \le 𝔼[X\mathbb{1}\lbrace X \gt M\rbrace] \to 0$ by dominated convergence). A clean measure-theoretic proof valid in $[0, \infty]$ without assuming $𝔼[X] \lt \infty$ writes $X(\omega) = \int _ {0}^{\infty} \mathbb{1}\lbrace X(\omega) \gt u\rbrace\thinspace du$ for every $\omega \in \Omega$; since $(\omega, u) \mapsto \mathbb{1}\lbrace X(\omega) - u \gt 0\rbrace$ is $(ℱ \otimes ℬ((0, \infty)))$-measurable and nonnegative on the $\sigma$-finite product space $(\Omega \times (0, \infty), ℙ \otimes \lambda)$, Tonelli's theorem gives $𝔼[X] = \int _ {\Omega}(\int _ {0}^{\infty} \mathbb{1}\lbrace X(\omega) \gt u\rbrace\thinspace du)\thinspace dℙ(\omega) = \int _ {0}^{\infty}(\int _ {\Omega} \mathbb{1}\lbrace X(\omega) \gt u\rbrace\thinspace dℙ(\omega))\thinspace du = \int _ {0}^{\infty} ℙ[X \gt u]\thinspace du$ (and similarly $𝔼[X^{r}] = r\int _ {0}^{\infty} u^{r-1}ℙ[X \gt u]\thinspace du$ for every $r \gt 0$).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 171-175; proof lines 514-520; manuscript p. 982.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1276-L1283)

---

### Result (Jensen's Inequality B.27)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.9

**Regime.** random vector X with E&#124;&#124;X&#124;&#124; < infty and E&#124;g(X)&#124; < infty; convex (or concave) function g: R^m -> R

**Delivers.** Jensen's inequality g(E[X]) <= E[g(X)] (reversed for concave g)

**Statement.**
**Jensen's Inequality**. If $g(x): ℝ^{m} \rightarrow ℝ$ is convex, then for any random vector $X \in ℝ^{k}$ for which $𝔼\Vert X\Vert\lt\infty$ and $𝔼\vert g(X)\vert\lt\infty$,

$$
    g(𝔼[X]) \leq 𝔼[g(X)] . \qquad (\text{B.27})
$$

If $g(\cdot)$ is concave the inequality is reversed.

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.9."

**Note (printed slip).** The statement prints $\text{'}X \in ℝ^k$' while $g(x) : ℝ^m \to ℝ$ is evaluated at $X$; read $\text{'}X \in ℝ^m$'.

**Note (addendum).** Mathematical completion (integrability hypotheses and omitted proof on $ℝ^{m}$): Let $m \ge 1$, let $X : (\Omega, ℱ, ℙ) \to ℝ^{m}$ be Borel measurable with $𝔼\Vert X\Vert \lt \infty$ (so $\boldsymbol{\mu} := 𝔼[X] \in ℝ^{m}$ exists), and let $g : ℝ^{m} \to ℝ$ be convex (`ConvexOn.map_integral_le` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 2.9` and Davidson (1994, Theorem 9.12)). Every finite-valued convex function on all of $ℝ^{m}$ is automatically continuous on $ℝ^{m}$ (hence Borel measurable): on any cube $[-\delta, \delta]^{m}$, expressing $𝒚$ as a convex combination of the $2^{m}$ vertices bounds $g$ above by $M _ {\delta} := \max _ {𝒗 \in \lbrace-\delta, \delta\rbrace^{m}} g(\boldsymbol{\mu} + 𝒗)$, and convexity along rays through $\boldsymbol{\mu}$ yields $\vert g(𝒚) - g(\boldsymbol{\mu})\vert \le (M _ {\delta} - g(\boldsymbol{\mu}))\delta^{-1}\Vert 𝒚 - \boldsymbol{\mu}\Vert _ {\infty}$ for $\Vert 𝒚 - \boldsymbol{\mu}\Vert _ {\infty} \le \delta$. Moreover, in $[-\infty, \infty]$, $g(X)$ always has a well-defined expectation in $(-\infty, \infty]$ with $𝔼[g(X)^{-}] \lt \infty$ (though `Mathlib`'s Bochner integral additionally requires $𝔼\vert g(X)\vert \lt \infty$, since `integral` returns ${0}$ on non-integrable functions: for $g(x) = e^{x}$ and $X$ with density $e^{-\vert x\vert}/2$, $𝔼[X] = 0$ and $g(0) = 1$, while $𝔼[e^{X}] = +\infty$). *Proof*: Because $g$ is continuous and convex on $ℝ^{m}$, its epigraph $E := \lbrace(𝒙, t) \in ℝ^{m} \times ℝ : t \ge g(𝒙)\rbrace$ is nonempty, closed, and convex in $ℝ^{m+1}$. For $𝒑 _ {0} := (\boldsymbol{\mu}, g(\boldsymbol{\mu}) - 1) \notin E$, let $𝒒 = (𝒙 _ {0}, t _ {0}) \in E$ minimize $\Vert 𝒛 - 𝒑 _ {0}\Vert$ over $𝒛 \in E$ (attained on a closed ball intersect $E$); for every $𝒛 \in E$ and $\alpha \in (0, 1)$, $\Vert 𝒒 + \alpha(𝒛 - 𝒒) - 𝒑 _ {0}\Vert^{2} \ge \Vert 𝒒 - 𝒑 _ {0}\Vert^{2}$ gives $(𝒒 - 𝒑 _ {0})^{\prime}(𝒛 - 𝒒) \ge 0$. Writing $𝒒 - 𝒑 _ {0} = (𝒗, \gamma)$ with $𝒗 \in ℝ^{m}$ and $\gamma = t _ {0} - g(\boldsymbol{\mu}) + 1 \in ℝ$, evaluating at $𝒛 = (𝒙 _ {0}, t _ {0} + 1) \in E$ gives ${\gamma \ge 0}$; if $\gamma = 0$, then $𝒗 \ne 𝟎$ and $𝒗^{\prime}(𝒙 - 𝒙 _ {0}) \ge 0$ for all $(𝒙, g(𝒙)) \in E$ ($𝒙 \in ℝ^{m}$), failing at $𝒙 = 𝒙 _ {0} - 𝒗$. Thus ${\gamma \gt 0}$; setting $𝒃 := -𝒗/\gamma \in ℝ^{m}$ and evaluating at $𝒛 = (𝒙, g(𝒙)) \in E$ gives $g(𝒙) \ge t _ {0} + 𝒃^{\prime}(𝒙 - 𝒙 _ {0})$ for all $𝒙 \in ℝ^{m}$, while $0 \lt \Vert 𝒒 - 𝒑 _ {0}\Vert^{2} \le \Vert(\boldsymbol{\mu}, g(\boldsymbol{\mu})) - 𝒑 _ {0}\Vert^{2} = 1$ only bounds $\Vert 𝒒 - 𝒑 _ {0}\Vert$, so this hyperplane passes through $𝒒$ but need not touch the graph of $g$ at $\boldsymbol{\mu}$; repeating for $𝒑 _ {k} := (\boldsymbol{\mu}, g(\boldsymbol{\mu}) - k^{-1})$ ($k \ge 1$) produces unit normals $(𝒖 _ {k}, \gamma _ {k})$ on the compact sphere $𝕊^{m}$ with $\gamma _ {k} \gt 0$, passing to a convergent subsequence $(𝒖 _ {k _ {j}}, \gamma _ {k _ {j}}) \to (𝒖 _ {\ast}, \gamma _ {\ast})$ yields $𝒖 _ {\ast}^{\prime}(𝒙 - \boldsymbol{\mu}) + \gamma _ {\ast}(g(𝒙) - g(\boldsymbol{\mu})) \ge 0$ for all $𝒙 \in ℝ^{m}$ with $\gamma _ {\ast} \gt 0$ (again since $\mathop{\mathrm{dom}}\nolimits(g) = ℝ^{m}$), and setting $𝒃 _ {\ast} := -𝒖 _ {\ast}/\gamma _ {\ast} \in ℝ^{m}$ gives the exact supporting hyperplane $g(𝒙) \ge g(\boldsymbol{\mu}) + 𝒃 _ {\ast}^{\prime}(𝒙 - \boldsymbol{\mu})$ for all $𝒙 \in ℝ^{m}$. Substituting $𝒙 = X$ shows $g(X)^{-} \le (\vert g(\boldsymbol{\mu})\vert + \Vert 𝒃 _ {\ast}\Vert\thinspace\Vert X - \boldsymbol{\mu}\Vert) \in L^{1}(ℙ)$ and $g(X) \ge g(\boldsymbol{\mu}) + 𝒃 _ {\ast}^{\prime}(X - \boldsymbol{\mu})$, so taking expectations yields $𝔼[g(X)] \ge g(\boldsymbol{\mu}) + 𝒃 _ {\ast}^{\prime}(𝔼[X] - \boldsymbol{\mu}) = g(𝔼[X])$. If $g$ is strictly convex and $𝔼\vert g(X)\vert \lt \infty$, equality holds iff $X = 𝔼[X]$ $ℙ$-a.s.; for concave $g$, apply (B.27) to $-g$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 177-183; manuscript p. 982.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1317-L1327). Also: [`result_jensen_s_inequality_b_2_strict_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1329-L1349)

---

### Result (Conditional Jensen's Inequality B.28)

**Depends on:** Result (Jensen's Inequality B.27)

**Regime.** random vectors (Y, X) in R^m x R^k with E&#124;&#124;Y&#124;&#124; < infty and E&#124;&#124;g(Y)&#124;&#124; < infty; convex (or concave) function g: R^m -> R

**Delivers.** conditional Jensen's inequality g(E[Y &#124; X]) <= E[g(Y) &#124; X] (reversed for concave g)

**Statement.**
**Conditional Jensen's Inequality**. If $g(x): ℝ^{m} \rightarrow ℝ$ is convex, then for any random variables $(Y, X) \in ℝ^{m} \times ℝ^{k}$ for which $𝔼\Vert Y\Vert\lt\infty$ and $𝔼\Vert g(Y)\Vert\lt\infty$,

$$
    g(𝔼[Y \mid X]) \leq 𝔼[g(Y) \mid X] . \qquad (\text{B.28})
$$

If $g(x)$ is concave the inequality is reversed.

**Proof.**
**Proof of Conditional Jensen's Inequality (B.28)**. Apply Jensen's inequality to the conditional distribution.

**Note (addendum).** Mathematical completion (rigorous $\text{sub-}\sigma$-field proof): Let $Y : (\Omega, ℱ, ℙ) \to ℝ^{m}$ ($m \ge 1$) and $X$ (or any $\text{sub-}\sigma$-field $𝒢 := \sigma(X) \subseteq ℱ$) satisfy $𝔼\Vert Y\Vert \lt \infty$ and $𝔼\vert g(Y)\vert \lt \infty$ (reading $\vert g(Y)\vert$ for the printed $\Vert g(Y)\Vert$ since $g : ℝ^{m} \to ℝ$ is scalar-valued), where $g : ℝ^{m} \to ℝ$ is convex; then (B.28) holds $ℙ$-almost surely (cf. `hansen_2022_probabilitystatistics :: Theorem 4.13` and Davidson (1994, Theorem 10.18)). Because the printed 1-line appeal to a conditional distribution requires justifying regular conditional probabilities or bypassing them, here is a direct measure-theoretic proof valid for any $\text{sub-}\sigma$-field $𝒢 \subseteq ℱ$: let $\lbrace\boldsymbol{\mu} _ {k}\rbrace _ {k=1}^{\infty} = ℚ^{m}$ be a countable dense subset of $ℝ^{m}$. By the supporting-hyperplane construction in `Result (Jensen's Inequality B.27)`, for each $k \ge 1$ there exists $𝒃 _ {k} \in ℝ^{m}$ such that $g(𝒚) \ge \ell _ {k}(𝒚) := g(\boldsymbol{\mu} _ {k}) + 𝒃 _ {k}^{\prime}(𝒚 - \boldsymbol{\mu} _ {k})$ for all $𝒚 \in ℝ^{m}$; moreover, for any $𝒚 \in ℝ^{m}$, choosing $\boldsymbol{\mu} _ {k _ {j}} \to 𝒚$ and noting that subgradients $𝒃 _ {k _ {j}}$ are locally bounded on compact neighborhoods of $𝒚$ ($\Vert 𝒃 _ {k _ {j}}\Vert \le \delta^{-1}\sup _ {\Vert 𝒛-𝒚\Vert\le 2\delta}\vert g(𝒛) - g(\boldsymbol{\mu} _ {k _ {j}})\vert$) gives $\lim _ {j \to \infty} \ell _ {k _ {j}}(𝒚) = g(𝒚)$, whence $g(𝒚) = \sup _ {k \ge 1} \ell _ {k}(𝒚)$ for every $𝒚 \in ℝ^{m}$. By linearity and $ℙ$-a.s. monotonicity of conditional expectation (`MeasureTheory.condExp_mono` in `Mathlib`), for each $k \ge 1$ there is a $ℙ$-null set $N _ {k}$ outside which $𝔼[g(Y) \mid 𝒢] \ge 𝔼[\ell _ {k}(Y) \mid 𝒢] = g(\boldsymbol{\mu} _ {k}) + 𝒃 _ {k}^{\prime}(𝔼[Y \mid 𝒢] - \boldsymbol{\mu} _ {k}) = \ell _ {k}(𝔼[Y \mid 𝒢])$. Outside the countable union $N := \bigcup _ {k=1}^{\infty} N _ {k}$ ($ℙ[N] = 0$), taking $\sup _ {k \ge 1}$ yields $𝔼[g(Y) \mid 𝒢] \ge \sup _ {k \ge 1} \ell _ {k}(𝔼[Y \mid 𝒢]) = g(𝔼[Y \mid 𝒢])$, i.e., $g(𝔼[Y \mid X]) \le 𝔼[g(Y) \mid X]$ $ℙ$-a.s.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 185-191; proof lines 524-524; manuscript p. 982.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1351-L1367)

---

### Result (Conditional Expectation Inequality B.29)

**Depends on:** Result (Conditional Jensen's Inequality B.28), Theorem 2.1

**Regime.** random variables (Y, X) in R x R^k; exponent r >= 1 with E&#124;Y&#124;^r < infty

**Delivers.** L^r contraction property of conditional expectation E&#124;E(Y &#124; X)&#124;^r <= E&#124;Y&#124;^r < infty

**Statement.**
**Conditional Expectation Inequality**. For any $r \geq 1$ and for any random variables $(Y, X) \in ℝ \times ℝ^{k}$ such that $𝔼\vert Y\vert^{r}\lt\infty$,

$$
    𝔼\vert 𝔼(Y \mid X)\vert^{r} \leq 𝔼\vert Y\vert^{r}\lt\infty . \qquad (\text{B.29})
$$

**Referenced equations:**

$$
    g(𝔼[Y \mid X]) \leq 𝔼[g(Y) \mid X] . \qquad (\text{B.28})
$$

**Proof.**
**Proof of Conditional Expectation Inequality (B.29)**. As the function $\vert u\vert^{r}$ is convex for $r \geq 1$, the conditional Jensen's inequality (B.28) implies

$$
    \vert 𝔼[Y \mid X]\vert^{r} \leq 𝔼\left[\vert Y\vert^{r} \mid X\right] .
$$

Taking unconditional expectations and the law of iterated expectations, we obtain

$$
    𝔼\left[\vert 𝔼[Y \mid X]\vert^{r}\right] \leq 𝔼\left[𝔼\left[\vert Y\vert^{r} \mid X\right]\right]=𝔼\left[\vert Y\vert^{r}\right]\lt\infty
$$

as required.

**Note (addendum).** Mathematical completion: Assume $Y : (\Omega, ℱ, ℙ) \to ℝ$ is Borel measurable with $𝔼\vert Y\vert^{r} \lt \infty$ for some $r \ge 1$, and let $X$ be any random element (or $𝒢 = \sigma(X) \subseteq ℱ$ any $\text{sub-}\sigma$-field; cf. `hansen_2022_probabilitystatistics :: Theorem 4.14`). First, $\vert y\vert \le 1 + \vert y\vert^{r}$ (or `Result (Lyapunov's Inequality B.35)`) ensures $𝔼\vert Y\vert \le 1 + 𝔼\vert Y\vert^{r} \lt \infty$, so $𝔼[Y \mid X] \in L^{1}(ℙ)$ is well-defined before invoking `Result (Conditional Jensen's Inequality B.28)` with convex $g(u) := \vert u\vert^{r}$ ($r \ge 1$); taking unconditional expectations via monotonicity and the law of iterated expectations $𝔼[𝔼[\vert Y\vert^{r} \mid X]] = 𝔼\vert Y\vert^{r}$ then shows conditional expectation is a contraction on $L^{r}(ℙ)$ (likewise $𝔼\Vert 𝔼[Y \mid X]\Vert^{r} \le 𝔼\Vert Y\Vert^{r}$ for $Y \in ℝ^{m}$ using convex $g(𝒚) = \Vert 𝒚\Vert^{r}$). The restriction $r \ge 1$ cannot be weakened to $0 \lt r \lt 1$: for $ℙ[Y = 0] = ℙ[Y = 2] = 1/2$, trivial $X \equiv 0$, and $r = 1/2$, $𝔼\vert 𝔼[Y \mid X]\vert^{1/2} = 1 \gt 2^{-1/2} = 𝔼\vert Y\vert^{1/2}$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 193-197; proof lines 526-538; manuscript p. 982.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1393-L1422). Also: [`result_conditional_expectation_inequality_b_vector`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1424-L1458)

---

### Result (Expectation Inequality B.30)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.10

**Regime.** random vector Y in R^m with E&#124;&#124;Y&#124;&#124; < infty

**Delivers.** norm of expectation bound &#124;&#124;E[Y]&#124;&#124; <= E&#124;&#124;Y&#124;&#124;

**Statement.**
**Expectation Inequality**. For any random vector $Y \in ℝ^{m}$ with $𝔼\Vert Y\Vert\lt\infty$,

$$
    \Vert 𝔼[Y]\Vert \leq 𝔼\Vert Y\Vert . \qquad (\text{B.30})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.10."

**Note (addendum).** Mathematical completion (omitted proof of vector expectation triangle inequality): Assume $m \ge 1$ and $Y : (\Omega, ℱ, ℙ) \to ℝ^{m}$ is Borel measurable with $𝔼\Vert Y\Vert \lt \infty$ (so every coordinate satisfies $𝔼\vert Y _ {j}\vert \le 𝔼\Vert Y\Vert \lt \infty$ and $𝔼[Y] = (𝔼[Y _ {1}], \dots, 𝔼[Y _ {m}])^{\prime} \in ℝ^{m}$ is finite; `norm_integral_le_integral_norm` in `Mathlib`, cf. `hansen_2022_probabilitystatistics :: Theorem 2.10`). *Proof*: Either apply `Result (Jensen's Inequality B.27)` to the convex Euclidean norm $g(𝒚) := \Vert 𝒚\Vert$ on $ℝ^{m}$ (`Result (Triangle Inequality B.14)` gives $\Vert\alpha 𝒚 _ {1} + (1-\alpha)𝒚 _ {2}\Vert \le \alpha\Vert 𝒚 _ {1}\Vert + (1-\alpha)\Vert 𝒚 _ {2}\Vert$), or argue directly from `Result (Schwarz Inequality B.12)`: if $\boldsymbol{\mu} := 𝔼[Y] = 𝟎$ then $\Vert\boldsymbol{\mu}\Vert = 0 \le 𝔼\Vert Y\Vert$, and if $\boldsymbol{\mu} \ne 𝟎$ then setting $𝒖 := \boldsymbol{\mu}/\Vert\boldsymbol{\mu}\Vert$ ($\Vert 𝒖\Vert = 1$) gives $\Vert 𝔼[Y]\Vert = 𝒖^{\prime}𝔼[Y] = 𝔼[𝒖^{\prime}Y] \le 𝔼[\Vert 𝒖\Vert\thinspace\Vert Y\Vert] = 𝔼\Vert Y\Vert$ (with equality iff $Y = c𝒖$ $ℙ$-a.s. for a scalar random variable $c \ge 0$). The inequality holds for any random matrix $Y \in ℝ^{m \times n}$ under either the spectral or Frobenius norm (by the first argument, every norm being convex), and the equality characterization carries over to the Frobenius norm but not to the spectral norm: $Y = \mathop{\mathrm{diag}}\nolimits(1, 0)$ or $Y = 𝑰 _ {2}$ with probability ${1}/2$ each gives $\Vert 𝔼[Y]\Vert = \Vert\mathop{\mathrm{diag}}\nolimits(1, 1/2)\Vert = 1 = 𝔼\Vert Y\Vert$, although $Y$ is not a.s. a nonnegative multiple of one fixed matrix.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 199-203; manuscript p. 982.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1460-L1466)

---

### Result (Hölder's Inequality B.31)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 4.15

**Regime.** random m x n matrices X and Y; conjugate exponents p > 1 and q > 1 with 1/p + 1/q = 1; no moment condition stated explicitly

**Delivers.** matrix moment Hölder bound E&#124;&#124;X'Y&#124;&#124; <= (E&#124;&#124;X&#124;&#124;^p)^{1/p} (E&#124;&#124;Y&#124;&#124;^q)^{1/q}

**Statement.**
**Hölder's Inequality**. For any $p\gt1$ and $q\gt1$ such that $\frac{1}{p}+\frac{1}{q}=1$, and any random $m \times n$ matrices $X$ and $Y$,

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}\left(𝔼\Vert Y\Vert^{q}\right)^{1 / q} . \qquad (\text{B.31})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 4.15."

**Note (addendum).** Mathematical completion (omitted proof of matrix $L^{p}\text{–}L^{q}$ Hölder inequality): Let $m, n \ge 1$, let $X, Y : (\Omega, ℱ, ℙ) \to ℝ^{m \times n}$ be Borel-measurable random matrices equipped with either the spectral norm $\Vert\cdot\Vert$ or the Frobenius norm $\Vert\cdot\Vert _ {F}$, and let $p, q \in (1, \infty)$ satisfy $\frac{1}{p} + \frac{1}{q} = 1$ with $𝔼\Vert X\Vert^{p} \lt \infty$ and $𝔼\Vert Y\Vert^{q} \lt \infty$ (valid also in $[0, \infty]$ under $0 \cdot \infty = 0$, and at $p = 1, q = \infty$ with essential supremum $\Vert Y\Vert _ {L^{\infty}}$; `ENNReal.lintegral_mul_le_Lp_mul_Lq` in `Mathlib`, cf. `hansen_2022_probabilitystatistics :: Theorem 4.15` and Davidson (1994, Theorem 9.21)). *Proof*: Because $\Vert X^{\prime}\Vert = \Vert X\Vert$ (`Theorem A.2` part 4 on $XX^{\prime}$ vs $X^{\prime}X$) and $\Vert X^{\prime}\Vert _ {F} = \Vert X\Vert _ {F}$, `Result (Schwarz Matrix Inequality B.15)` applied to the conformable $n \times m$ and $m \times n$ matrices $X^{\prime}$ and $Y$ gives $\Vert X^{\prime}Y\Vert \le \Vert X^{\prime}\Vert\thinspace\Vert Y\Vert = \Vert X\Vert\thinspace\Vert Y\Vert$ pointwise, while `Result (Expectation Inequality B.30)` (extended to $ℝ^{n \times n}$ via subadditivity and homogeneity of $\Vert\cdot\Vert$: choosing a dual functional $\ell$ of norm ${1}$ on $ℝ^{n \times n}$ with $\ell(𝔼[X^{\prime}Y]) = \Vert 𝔼[X^{\prime}Y]\Vert$ gives $\Vert 𝔼[X^{\prime}Y]\Vert = 𝔼[\ell(X^{\prime}Y)] \le 𝔼\Vert X^{\prime}Y\Vert$) yields $\Vert 𝔼[X^{\prime}Y]\Vert \le 𝔼\Vert X^{\prime}Y\Vert \le 𝔼[\Vert X\Vert\thinspace\Vert Y\Vert]$. Set $a := (𝔼\Vert X\Vert^{p})^{1/p} \in [0, \infty)$ and $b := (𝔼\Vert Y\Vert^{q})^{1/q} \in [0, \infty)$. If $a = 0$ (resp. $b = 0$), then $\Vert X\Vert = 0$ $ℙ$-a.s. (resp. $\Vert Y\Vert = 0$ $ℙ$-a.s.), so $\Vert X\Vert\thinspace\Vert Y\Vert = 0$ $ℙ$-a.s. and all terms in (B.31) equal ${0}$. If $a \gt 0$ and $b \gt 0$, applying `Result (Geometric Mean Inequality B.4)` pointwise to $u = \Vert X\Vert^{p}/a^{p} \ge 0$ and $v = \Vert Y\Vert^{q}/b^{q} \ge 0$ with weights $(1/p, 1/q)$ gives $\frac{\Vert X\Vert\thinspace\Vert Y\Vert}{ab} = u^{1/p}v^{1/q} \le \frac{\Vert X\Vert^{p}}{pa^{p}} + \frac{\Vert Y\Vert^{q}}{qb^{q}}$; taking expectations yields $\frac{𝔼[\Vert X\Vert\thinspace\Vert Y\Vert]}{ab} \le \frac{1}{p} + \frac{1}{q} = 1$, proving (B.31). On a probability space conjugacy can be relaxed to $1/p + 1/q \le 1$ (with $p' := q/(q - 1) \le p$, apply (B.31) to $(p', q)$ and then `Result (Lyapunov's Inequality B.35)`), but not further: if $1/p + 1/q \gt 1$ and $X = Y = \mathbb{1} _ {A}$ with $ℙ[A] = \eta \in (0, 1)$, $\eta \gt \eta^{1/p + 1/q}$ violates (B.31).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 205-209; manuscript p. 982.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1685-L1704)

---

### Result (Cauchy-Schwarz Inequality B.32)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 4.11

**Regime.** random m x n matrices X and Y; no moment condition stated explicitly

**Delivers.** matrix moment Cauchy-Schwarz bound E&#124;&#124;X'Y&#124;&#124; <= (E&#124;&#124;X&#124;&#124;^2)^{1/2} (E&#124;&#124;Y&#124;&#124;^2)^{1/2}

**Statement.**
**Cauchy-Schwarz Inequality**. For any random $m \times n$ matrices $X$ and $Y$,

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\Vert Y\Vert^{2}\right)^{1 / 2} . \qquad (\text{B.32})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 4.11."

**Note (addendum).** Mathematical completion (omitted proof of matrix $L^{2}$ Cauchy–Schwarz inequality): Let $m, n \ge 1$ and let $X, Y : (\Omega, ℱ, ℙ) \to ℝ^{m \times n}$ be Borel-measurable random matrices with $𝔼\Vert X\Vert^{2} \lt \infty$ and $𝔼\Vert Y\Vert^{2} \lt \infty$, under either the spectral norm $\Vert\cdot\Vert$ or the Frobenius norm $\Vert\cdot\Vert _ {F}$ (cf. `hansen_2022_probabilitystatistics :: Theorem 4.11`). *Proof*: Specialize `Result (Hölder's Inequality B.31)` to $p = q = 2$ ($\frac{1}{2} + \frac{1}{2} = 1$) to obtain $\Vert 𝔼[X^{\prime}Y]\Vert \le 𝔼\Vert X^{\prime}Y\Vert \le 𝔼[\Vert X\Vert\thinspace\Vert Y\Vert] \le (𝔼\Vert X\Vert^{2})^{1/2}(𝔼\Vert Y\Vert^{2})^{1/2}$ (equivalently, $𝔼[(\Vert X\Vert - t\Vert Y\Vert)^{2}] \ge 0$ for all $t \in ℝ$ has nonpositive discriminant $(𝔼[\Vert X\Vert\thinspace\Vert Y\Vert])^{2} - (𝔼\Vert X\Vert^{2})(𝔼\Vert Y\Vert^{2}) \le 0$). For scalar random variables ($m = n = 1$), equality $\vert 𝔼[XY]\vert = (𝔼[X^{2}])^{1/2}(𝔼[Y^{2}])^{1/2}$ holds if and only if $X$ and $Y$ are $ℙ$-a.s. linearly dependent ($\alpha X + \beta Y = 0$ $ℙ$-a.s. for some $(\alpha, \beta) \ne (0, 0){}$).

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 211-215; manuscript p. 982.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1706-L1725)

---

[Previous part](part_01.md) · [Next part](part_03.md)
