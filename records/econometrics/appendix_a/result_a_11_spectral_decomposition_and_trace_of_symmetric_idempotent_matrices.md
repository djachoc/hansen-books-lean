[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)

**Depends on:** Definition (A.5 trace), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.10 positive semi-definite and positive definite matrices), Definition (A.11 idempotent matrix), Theorem A.2, Theorem A.3, Theorem A.4

**Regime.** Deterministic; k x k real symmetric idempotent matrix A of rank r.

**Delivers.** Eigenvalues in {0, 1} with r ones and k - r zeros, block spectral representation (A.4), tr(A) = rank(A), and positive semi-definiteness.

**Statement.**
If $𝑨$ is idempotent and symmetric with rank $r$ then it has $r$ eigenvalues which equal 1 and $k-r$ eigenvalues which equal 0 .

Thus the spectral decomposition of an idempotent matrix $𝑨$ takes the form

$$
    𝑨=𝑯\left[\begin{array}{cc}
    𝑰 _ {r} & 0 \cr
    0 & 0 _ {k-r}
    \end{array}\right] 𝑯^{\prime} \qquad (\text{A.4})
$$

with $𝑯^{\prime} 𝑯=𝑰 _ {k}$. Additionally, $\mathop{\mathrm{tr}}\nolimits(𝑨)=\mathop{\mathrm{rank}}\nolimits(𝑨)$ and $𝑨$ is positive semi-definite.

**Proof.**
To see this, by the spectral decomposition we can write $𝑨=𝑯 \Lambda 𝑯^{\prime}$ where $𝑯$ is orthonormal and $\Lambda$ contains the eigenvalues. Then

$$
    𝑨=𝑨 𝑨=𝑯 \Lambda 𝑯^{\prime} 𝑯 \Lambda 𝑯^{\prime}=𝑯 \Lambda^{2} 𝑯^{\prime} .
$$

We deduce that $\Lambda^{2}=\Lambda$ and $\lambda _ {i}^{2}=\lambda _ {i}$ for $i=1, \ldots, k$. Hence each $\lambda _ {i}$ must equal either 0 or 1. Since the rank of $𝑨$ is $r$, and the rank equals the number of positive eigenvalues, it follows that

$$
    \Lambda=\left[\begin{array}{cc}
    𝑰 _ {r} & 0 \cr
    0 & 0 _ {k-r}
    \end{array}\right] .
$$

**Note (addendum).** Mathematical completion (audit of proof and distinction between symmetric and general idempotents): Assume $k \ge 1$ and symmetric idempotent $𝑨 \in ℝ^{k \times k}$ ($𝑨 = 𝑨^{\prime} = 𝑨^{2}$) of rank $r \in \lbrace0, \dots, k\rbrace$. In the printed proof, deducing $\boldsymbol{\Lambda}^{2} = \boldsymbol{\Lambda}$ from $\boldsymbol{H\Lambda H}^{\prime} = \boldsymbol{H\Lambda}^{2}𝑯^{\prime}$ uses left-multiplication by $𝑯^{\prime}$ and right-multiplication by $𝑯$ with $𝑯^{\prime}𝑯 = 𝑰 _ {k}$; permuting the $r$ unit eigenvalues to the first $r$ positions yields (A.4), $𝑨 = 𝑨^{\prime}𝑨$ gives $𝒄^{\prime}𝑨𝒄 = \Vert 𝑨𝒄\Vert^{2} \ge 0$ for every $𝒄$, so $𝑨 \ge 0$, and item 2 of `Theorem A.2` gives $\mathop{\mathrm{tr}}\nolimits(𝑨) = \sum _ {i=1}^{k} \lambda _ {i} = r = \mathop{\mathrm{rank}}\nolimits(𝑨)$. Crucially, $\lambda _ {i} \in \lbrace0, 1\rbrace$ and $\mathop{\mathrm{tr}}\nolimits(𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨)$ hold for **every** idempotent matrix $𝑨 = 𝑨^{2} \in ℝ^{k \times k}$ *without* assuming symmetry (Magnus and Neudecker (2019, Theorem 1.21)): every $𝒙 \in ℝ^{k}$ decomposes as $𝒙 = 𝑨𝒙 + (𝑰 _ {k} - 𝑨)𝒙 \in \mathop{\mathrm{col}}\nolimits(𝑨) + \ker(𝑨)$, and if $𝒛 = 𝑨𝒚 \in \mathop{\mathrm{col}}\nolimits(𝑨) \cap \ker(𝑨)$ then $𝒛 = 𝑨𝒚 = 𝑨^{2}𝒚 = 𝑨𝒛 = 𝟎$, so $ℝ^{k} = \mathop{\mathrm{col}}\nolimits(𝑨) \oplus \ker(𝑨)$; concatenating a basis of $\mathop{\mathrm{col}}\nolimits(𝑨)$ ($𝑨𝒑 _ {j} = 𝒑 _ {j}$, $1 \le j \le r$) with a basis of $\ker(𝑨)$ ($𝑨𝒑 _ {j} = 𝟎$, $r \lt j \le k$) forms a nonsingular $𝑷$ with $𝑷^{-1}𝑨𝑷 = \mathop{\mathrm{diag}}\nolimits(𝑰 _ {r}, 𝟎 _ {k-r})$, whence $\mathop{\mathrm{tr}}\nolimits(𝑨) = \mathop{\mathrm{tr}}\nolimits(𝑷^{-1}𝑨𝑷) = r = \mathop{\mathrm{rank}}\nolimits(𝑨)$. Symmetry $𝑨 = 𝑨^{\prime}$ is needed specifically for *orthogonal* diagonalizability ($\mathop{\mathrm{col}}\nolimits(𝑨) \perp \ker(𝑨){}$) and positive semi-definiteness $𝑨 \ge 0$.

**Note.** The derivation ('To see this, ...') sits between the opening eigenvalue claim and the concluding representation (A.4). Section A.11 Idempotent Matrices. Source passage: Appendix_A/Appendix_A.md, lines 495-495, 511-520; proof lines 496-509; manuscript p. 966.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1233-L1300). Also: [`result_A_11_spectral_decomposition_trace_symmetric_eigenvalues`](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1302-L1316)
