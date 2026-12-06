[Econometrics: records](../README.md) / [`ch11`](README.md)

### Result (11.14 fixed-k inconsistency of principal components factor loadings)

**Depends on:** Definition (11.13 communality and uniqueness), Theorem 11.9

**Regime.** Fixed dimension k as n -> infty; Sigma_hat ->\_p Sigma = Lambda Lambda' + Psi with distinct leading eigenspace and diagonal Psi not proportional to I_k.

**Delivers.** Asymptotic inconsistency of the principal-components loading estimator Lambda_hat for the range space of Lambda when k is fixed.

**Statement.**
Unfortunately, $\widehat{\Lambda}$ is inconsistent for $\Lambda$ if $k$ is fixed, as we now show.

**Proof.**
By the WLLN and CMT, $\widehat{\Sigma} \xrightarrow[p]{ } \Sigma$ and $\widehat{𝑯} \xrightarrow[p]{ } 𝑯$, the first $r$ eigenvectors of $\Sigma$. When $\Psi$ is diagonal, the eigenvectors of $\Sigma=\Lambda \Lambda^{\prime}+\Psi$ do not lie in the range space of $\Lambda$ except in the special case $\Psi=\sigma^{2} 𝑰 _ {k}$. Consequently the estimator $\widehat{\Lambda}$ is inconsistent.

**Note (addendum).** Mathematical completion: Assume $(X _ {i}) _ {i=1}^{n}$ are i.i.d. in $ℝ^{k}$ ($k \gt r \ge 1$ fixed) with $𝔼[X _ {i}] = 0$, $𝔼\Vert X _ {i}\Vert^{2} \lt \infty$, $\Sigma = \Lambda\Lambda^{\prime} + \Psi$ ($\mathop{\mathrm{rank}}\nolimits(\Lambda) = r$), and eigengap $d _ {r}(\Sigma) \gt d _ {r+1}(\Sigma)$ so the $\text{rank-}r$ leading spectral projector $\widehat{𝑯}\widehat{𝑯}^{\prime} \xrightarrow{p} 𝑯𝑯^{\prime}$ by `Theorem 6.2` and `Theorem 6.6`. Two precise qualifications sharpen the proof's claim about $\mathop{\mathrm{col}}\nolimits(𝑯)$ vs $\mathop{\mathrm{col}}\nolimits(\Lambda)$: (1) *Subspace misalignment*: For symmetric ${\Psi \ge 0}$, $\mathop{\mathrm{col}}\nolimits(\Lambda)$ is spanned by $r$ eigenvectors of $\Sigma = \Lambda\Lambda^{\prime} + \Psi$ if and only if $\mathop{\mathrm{col}}\nolimits(\Lambda)$ is an invariant subspace of $\Psi$ ($\Psi\Lambda = \Lambda 𝑴$ for an $r \times r$ matrix $𝑴$). When $\Psi = \mathop{\mathrm{diag}}\nolimits(\psi _ {1}, \dots, \psi _ {k})$ and $r = 1$ with all non-zero loadings ($\lambda _ {j} \ne 0$ for all $j = 1, \dots, k$), $\Psi\lambda = c\lambda \iff \psi _ {1} = \dots = \psi _ {k} = \sigma^{2}$ (for example, at $k = 2, r = 1, \lambda = (1, 1)^{\prime}, \Psi = \mathop{\mathrm{diag}}\nolimits(2, 0)$, $\Sigma = \bigl[\substack{3\cr 1}\mkern4mu \substack{1\cr 1}\bigr]$ has leading eigenvector proportional to $(1 + \sqrt{2}, 1)^{\prime} \notin \mathop{\mathrm{span}}\nolimits\lbrace(1, 1)^{\prime}\rbrace$; if some $\lambda _ {j} = 0$, e.g. $\lambda = (2, 0)^{\prime}$ and $\Psi = \mathop{\mathrm{diag}}\nolimits(1, 1/2)$, $h _ {1} = (1, 0)^{\prime}$ can still lie in $\mathop{\mathrm{col}}\nolimits(\lambda)$ even though $\Psi \ne \sigma^{2}𝑰 _ {2}$). (2) *Amplitude inconsistency even when* $\Psi = \sigma^{2}𝑰 _ {k}$ ($\sigma^{2} \gt 0$): Even in the isotropic case $\Psi = \sigma^{2}𝑰 _ {k}$ where $\mathop{\mathrm{col}}\nolimits(𝑯) = \mathop{\mathrm{col}}\nolimits(\Lambda)$, $\widehat{d} _ {j} \xrightarrow{p} \lambda _ {j}(\Lambda^{\prime}\Lambda) + \sigma^{2} \gt \lambda _ {j}(\Lambda^{\prime}\Lambda)$, so $\widehat{\Lambda}\widehat{\Lambda}^{\prime} = \widehat{𝑯}\widehat{𝑫}\widehat{𝑯}^{\prime} \xrightarrow{p} \Lambda\Lambda^{\prime} + \sigma^{2}𝑯𝑯^{\prime} \ne \Lambda\Lambda^{\prime}$ remains upward-biased for fixed $k$ whenever $\sigma^{2} \gt 0$!

**Note.** The next three sentences apply the WLLN and CMT to Sigma_hat and H_hat and note that the leading eigenvectors of Lambda Lambda' + Psi do not span range(Lambda) unless Psi = sigma^2 I_k. Section 11.14 Approximate Factor Models. Source passage: Ch_11/Ch_11.md, lines 981-981; proof lines 982-982; manuscript p. 326.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L3438-L3599)
