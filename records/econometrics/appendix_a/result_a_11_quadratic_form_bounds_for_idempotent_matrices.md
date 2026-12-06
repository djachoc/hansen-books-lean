[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.11 quadratic form bounds for idempotent matrices)

**Depends on:** Definition (A.10 positive semi-definite and positive definite matrices), Definition (A.11 idempotent matrix), Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)

**Regime.** Deterministic; k x k idempotent matrix A (implicitly symmetric in the proof) and conformable k x 1 vector c.

**Delivers.** Idempotence of I - A and quadratic-form bounds c'Ac <= c'c and c'(I - A)c <= c'c in (A.5)-(A.6).

**Statement.**
If $𝑨$ is idempotent then $𝑰-𝑨$ is also idempotent.

One useful fact is that if $𝑨$ is idempotent then for any conformable vector $𝒄$,

$$
    \begin{aligned}
    𝒄^{\prime} 𝑨 𝒄 & \leq 𝒄^{\prime} 𝒄  \qquad (\text{A.5})
    \end{aligned}
$$

$$
    \begin{aligned}
    𝒄^{\prime}(𝑰-𝑨) 𝒄 & \leq 𝒄^{\prime} 𝒄 \qquad (\text{A.6})
    \end{aligned}
$$

**Proof.**
To see this, note that

$$
    𝒄^{\prime} 𝒄=𝒄^{\prime} 𝑨 𝒄+𝒄^{\prime}(𝑰-𝑨) 𝒄 .
$$

Since $𝑨$ and $𝑰-𝑨$ are idempotent they are both positive semi-definite, so both $𝒄^{\prime} 𝑨 𝒄$ and $𝒄^{\prime}(𝑰-𝑨) 𝒄$ are non-negative. Thus they must satisfy (A.5)-(A.6).

**Note (addendum).** The statement and its derivation assume only that $𝑨$ is idempotent, omitting symmetry. Without $𝑨=𝑨^{\prime}$, an idempotent matrix need not satisfy $𝒄^{\prime}𝑨𝒄\geq 0$ or $𝒄^{\prime}𝑨𝒄\leq 𝒄^{\prime}𝒄$ (for example, $𝑨=\bigl[\substack{1\cr 0}\mkern4mu \substack{2\cr 0}\bigr]$ satisfies $𝑨^2=𝑨$ yet gives $𝒄^{\prime}𝑨𝒄=3\gt2=𝒄^{\prime}𝒄$ and $𝒄^{\prime}(𝑰-𝑨)𝒄=-1\lt0$ for $𝒄=(1,1)^{\prime}$).

**Note (addendum).** Mathematical completion: First, idempotence of $𝑰 _ {k} - 𝑨$ holds for *any* idempotent $𝑨 \in ℝ^{k \times k}$ ($𝑨^{2} = 𝑨$) without symmetry: $(𝑰 _ {k} - 𝑨)^{2} = 𝑰 _ {k} - 𝑨 - 𝑨 + 𝑨^{2} = 𝑰 _ {k} - 𝑨$ (with $\mathop{\mathrm{rank}}\nolimits(𝑰 _ {k} - 𝑨) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {k} - 𝑨) = k - \mathop{\mathrm{rank}}\nolimits(𝑨){}$). Second, under the added symmetry hypothesis $𝑨 = 𝑨^{\prime}$ required for (A.5)–(A.6) (see addendum), $(𝑰 _ {k} - 𝑨)^{\prime} = 𝑰 _ {k} - 𝑨$ is also symmetric idempotent, so `Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)` gives $𝑨 \ge 0$ and $𝑰 _ {k} - 𝑨 \ge 0$; indeed, $𝒄^{\prime}𝑨𝒄 = 𝒄^{\prime}𝑨^{\prime}𝑨𝒄 = \Vert{𝑨𝒄}\Vert^{2} \ge 0$ and $𝒄^{\prime}(𝑰 _ {k} - 𝑨)𝒄 = \Vert(𝑰 _ {k} - 𝑨)𝒄\Vert^{2} \ge 0$, so the orthogonal Pythagorean decomposition $\Vert 𝒄\Vert^{2} = \Vert{𝑨𝒄}\Vert^{2} + \Vert(𝑰 _ {k} - 𝑨)𝒄\Vert^{2}$ yields $0 \le 𝒄^{\prime}𝑨𝒄 \le 𝒄^{\prime}𝒄$ (with equality on the right iff $𝒄 \in \mathop{\mathrm{col}}\nolimits(𝑨){}$) and $0 \le 𝒄^{\prime}(𝑰 _ {k} - 𝑨)𝒄 \le 𝒄^{\prime}𝒄$ (with equality on the right iff $𝒄 \in \ker(𝑨){}$).

**Note.** The derivation ('To see this, note that ...') immediately follows (A.5)-(A.6). Section A.11 Idempotent Matrices. Source passage: Appendix_A/Appendix_A.md, lines 525-539; proof lines 541-547; manuscript p. 966.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1332-L1365). Also: [`result_A_11_quadratic_form_bounds_idempotent_eq`](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1367-L1411)
