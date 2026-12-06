[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.14 properties of generalized eigenvalues and eigenvectors)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.13 matrix square root), Definition (A.14 generalized eigenvalues and eigenvectors), Theorem A.3

**Regime.** Deterministic; k x k matrices A and B (stated for real symmetric A, B and invertible B; see remark for B > 0).

**Delivers.** Reduction of generalized eigenproblems to standard eigenproblems of B^{-1/2} A B^{-1/2'} with B-orthonormal generalized eigenvectors V'BV = I_k, and shift property (B - A)v = Bv(1 - mu).

**Statement.**
If $𝑨$ and $𝑩$ are real and symmetric then the generalized eigenvalues are real.

Suppose in addition that $𝑩$ is invertible. Then the generalized eigenvalues of $𝑨$ with respect to $𝑩$ are equal to the eigenvalues of $𝑩^{-1 / 2} 𝑨 𝑩^{-1 / 2 \prime}$. The generalized eigenvectors $𝑽$ of $𝑨$ with respect to $𝑩$ are related to the eigenvectors $𝑯$ of $𝑩^{-1 / 2} 𝑨 𝑩^{-1 / 2 \prime}$ by the relationship $𝑽=𝑩^{-1 / 2 \prime} 𝑯$. This implies $𝑽^{\prime} 𝑩 𝑽=𝑰 _ {k}$. Thus the generalized eigenvectors are orthogonalized with respect to the matrix $𝑩$.

If $𝑨 𝒗=𝑩 𝒗 \mu$ then $(𝑩-𝑨) 𝒗=𝑩 𝒗(1-\mu)$. So a generalized eigenvalue of $𝑩-𝑨$ with respect to $𝑩$ is $1-\mu$ with associated eigenvector $𝒗$.

**Proof.** Not proved in source.

**Note (addendum).** The first two paragraphs state that generalized eigenvalues are real when $𝑨$ and $𝑩$ are real and symmetric, and express them via $𝑩^{-1/2}𝑨𝑩^{-1/2\prime}$ when $𝑩$ is invertible. Neither claim holds under symmetry and invertibility of $𝑩$ alone; the standard hypothesis is $𝑩\gt0$ (positive definiteness, as assumed in Section A.15): for $𝑨=\bigl[\substack{0\cr 1}\mkern4mu \substack{1\cr 0}\bigr]$ and $𝑩=\mathop{\mathrm{diag}}\nolimits(1,-1)$, $\mathop{\mathrm{det}}\nolimits(\mu 𝑩-𝑨)=-\mu^2-1=0$ has purely imaginary roots $\mu=\pm\mathrm{i}$, and a real matrix square root $𝑩^{1/2}$ is defined in Section A.13 only for $𝑩\gt0$.

**Note (addendum).** Mathematical completion (complete proof under $𝑨 = 𝑨^{\prime}$ and $𝑩 \gt 0$): Under the standard definite-pencil hypothesis $𝑨 = 𝑨^{\prime} \in ℝ^{k \times k}$ and $𝑩 \gt 0$ (needed in place of mere invertibility of symmetric $𝑩$; see addendum, Horn and Johnson (2012, Theorem 7.6.1), and Magnus and Neudecker (2019, Theorem 1.23)), let $𝑩^{1/2} \in ℝ^{k \times k}$ be any nonsingular matrix square root satisfying $𝑩 = 𝑩^{1/2}𝑩^{1/2\prime}$ (`Definition (A.13 matrix square root)`), set $𝑩^{-1/2} := (𝑩^{1/2})^{-1}$, and define $𝑺 := 𝑩^{-1/2}𝑨𝑩^{-1/2\prime} \in ℝ^{k \times k}$. *Proof*: Because $𝑨 = 𝑨^{\prime}$, $𝑺^{\prime} = 𝑩^{-1/2}𝑨^{\prime}𝑩^{-1/2\prime} = 𝑺$ is real symmetric. By items 3 and 4 of `Theorem A.1`, $\mathop{\mathrm{det}}\nolimits(\mu 𝑩 - 𝑨) = \mathop{\mathrm{det}}\nolimits(𝑩^{1/2}(\mu 𝑰 _ {k} - 𝑺)𝑩^{1/2\prime}) = \mathop{\mathrm{det}}\nolimits(𝑩)\mathop{\mathrm{det}}\nolimits(\mu 𝑰 _ {k} - 𝑺)$ with $\mathop{\mathrm{det}}\nolimits(𝑩) \gt 0$ (`Theorem A.4` item 3 and `Theorem A.2` item 1), so the generalized eigenvalues of $𝑨$ with respect to $𝑩$ coincide (including multiplicities) with the eigenvalues of $𝑺$, which are all real by `Theorem A.3` (note that if $𝑩 \lt 0$, negating $(𝑨, 𝑩) \mapsto (-𝑨, -𝑩)$ still gives real generalized eigenvalues). Spectrally decomposing $𝑺 = 𝑯𝑴𝑯^{\prime}$ with $𝑯^{\prime}𝑯 = 𝑰 _ {k}$ and $𝑴 = \mathop{\mathrm{diag}}\nolimits(\mu _ {1}, \dots, \mu _ {k})$ (`Theorem A.3`) and setting $𝑽 := 𝑩^{-1/2\prime}𝑯$ (nonsingular), we obtain $𝑽^{\prime}𝑩𝑽 = 𝑯^{\prime}𝑩^{-1/2}(𝑩^{1/2}𝑩^{1/2\prime})𝑩^{-1/2\prime}𝑯 = 𝑯^{\prime}𝑯 = 𝑰 _ {k}$ and $𝑨𝑽 = 𝑩^{1/2}𝑺𝑯 = 𝑩^{1/2}𝑯𝑴 = (𝑩^{1/2}𝑩^{1/2\prime})(𝑩^{-1/2\prime}𝑯)𝑴 = 𝑩𝑽𝑴$. Finally, for arbitrary $𝑨, 𝑩 \in ℂ^{k \times k}$, $𝑨𝒗 = 𝑩𝒗\mu$ ($𝒗 \ne 𝟎$) subtracts directly from $𝑩𝒗 = 𝑩𝒗\cdot 1$ to give $(𝑩 - 𝑨)𝒗 = 𝑩𝒗(1 - \mu)$.

**Note.** Section A.14 Generalized Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 613-617; manuscript p. 968.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L961-L1109). Also: [`result_A_14_properties_generalized_eigenvalues_eigenvectors_shift`](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1111-L1117)
