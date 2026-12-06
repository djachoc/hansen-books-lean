[Econometrics: records](../README.md) / [`ch11`](README.md)

### Result (11.12 covariance matrix and variance shares of principal components)

**Depends on:** Definition 11.1, Theorem 11.8, Theorem A.3

**Regime.** k x 1 random vector X with symmetric positive semi-definite covariance matrix Sigma = H D H', ordered eigenvalues d_1 >= ... >= d_k >= 0.

**Delivers.** Diagonal covariance var[U] = D (mutual uncorrelatedness of principal components), var[U_j] = d_j, and variance share d_j / tr(Sigma).

**Statement.**
This shows that $\mathop{\mathrm{var}}\nolimits\left[U _ {j}\right]=d _ {j}$ and the principal components are mutually uncorrelated. The relative variance contribution of the $j^{t h}$ principal component is $d _ {j} / \mathop{\mathrm{tr}}\nolimits(\Sigma)$.

**Proof.**
Another way to see the PCA construction is as follows. Since $\Sigma$ is symmetric the spectral decomposition (Theorem A.3) states that $\Sigma=𝑯 𝑫 𝑯^{\prime}$ where $𝑯=\left[h _ {1}, \ldots, h _ {k}\right]$ and $𝑫=\mathop{\mathrm{diag}}\nolimits\left(d _ {1}, \ldots, d _ {k}\right)$ are the eigenvectors and eigenvalues of $\Sigma$. Since $\Sigma$ is positive semi-definite the eigenvalues are real, non-negative, and ordered $d _ {1} \geq d _ {2} \geq \cdots \geq d _ {k}$. Let $U=\left(U _ {1}, \ldots, U _ {k}\right)$ be the principal components of $X$. By Theorem 11.8, $U=𝑯^{\prime} X$. The covariance matrix of $U$ is

$$
    \mathop{\mathrm{var}}\nolimits[U]=\mathop{\mathrm{var}}\nolimits\left[𝑯^{\prime} X\right]=𝑯^{\prime} \Sigma 𝑯=𝑫
$$

which is diagonal.

**Note (addendum).** Mathematical completion: Assume $𝔼\Vert X\Vert^{2} \lt \infty$, write the column vector of principal components as $U = (U _ {1}, \dots, U _ {k})^{\prime} = 𝑯^{\prime}X \in ℝ^{k}$ (supplying the transpose omitted on $(U _ {1}, \dots, U _ {k})$ in the proof), and for the relative variance contribution $d _ {j}/\mathop{\mathrm{tr}}\nolimits(\Sigma)$ additionally assume $\mathop{\mathrm{tr}}\nolimits(\Sigma) = \sum _ {\ell=1}^{k}\mathop{\mathrm{var}}\nolimits[X _ {\ell}] \gt 0$, i.e., $X$ is not degenerate at a deterministic constant $ℙ$-a.s. (if $X = \mu$ a.s., $\Sigma = 0$ and ${0}/0$ is undefined). Using cyclic invariance of the trace (`Result (A.5 trace of a matrix product)`) and $𝑯^{\prime}𝑯 = 𝑰 _ {k}$, $\mathop{\mathrm{tr}}\nolimits(\Sigma) = \mathop{\mathrm{tr}}\nolimits(𝑯𝑫𝑯^{\prime}) = \mathop{\mathrm{tr}}\nolimits(𝑫𝑯^{\prime}𝑯) = \mathop{\mathrm{tr}}\nolimits(𝑫) = \sum _ {j=1}^{k}d _ {j} = \sum _ {j=1}^{k}\mathop{\mathrm{var}}\nolimits[U _ {j}]$, so $d _ {j}/\mathop{\mathrm{tr}}\nolimits(\Sigma) \in [0, 1]$ and $\sum _ {j=1}^{k}d _ {j}/\mathop{\mathrm{tr}}\nolimits(\Sigma) = 1$.

**Note.** Section 11.12 applies the spectral decomposition Sigma = H D H' immediately before stating var[U_j] = d_j and the variance share. Here d_1 >= ... >= d_k denote the ordered eigenvalues of Sigma (written lambda_j in Theorem 11.8) and U = (U_1, ..., U_k)' = H'X. Section 11.12 Principal Component Analysis. Source passage: Ch_11/Ch_11.md, lines 812-812; proof lines 805-811; manuscript p. 321.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L1651-L1722)
