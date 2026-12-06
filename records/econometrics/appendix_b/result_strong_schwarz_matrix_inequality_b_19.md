[Econometrics: records](../README.md) / [`appendix_b`](README.md)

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
