[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.13 singular value decomposition)

**Depends on:** Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Definition (A.12 singular values)

**Regime.** Deterministic; k x r real matrix A.

**Delivers.** Singular value decomposition A = U Lambda V' with orthonormal U and V and k x r diagonal singular-value matrix Lambda.

**Statement.**
**Singular Value Decomposition**: If $𝑨$ is $k \times r$ then $𝑨=𝑼 \Lambda 𝑽^{\prime}$ where $𝑼$ is $k \times k, \boldsymbol{\Lambda}$ is $k \times r$ and $𝑽$ is $r \times r$. $𝑼$ and $𝑽$ are orthonormal ($𝑼^{\prime} 𝑼=𝑰 _ {k}$ and $𝑽^{\prime} 𝑽=𝑰 _ {r}$). $\Lambda$ is a diagonal matrix with the singular values of $𝑨$ on the diagonal.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (rectangular $\boldsymbol{\Lambda}$ structure and omitted proof of SVD): Let $𝑨 \in ℝ^{k \times r}$ ($k, r \ge 1$) have $\mathop{\mathrm{rank}}\nolimits(𝑨) = m \le \min(k, r)$ (Horn and Johnson (2012, Theorem 2.6.3), Horn and Johnson (2012, Corollary 2.6.7), and Magnus and Neudecker (2019, Theorem 1.16)). Here the $k \times r$ 'diagonal' matrix $\boldsymbol{\Lambda} = (\Lambda _ {ij}) \in ℝ^{k \times r}$ has $\Lambda _ {jj} = \sigma _ {j}$ for $1 \le j \le \min(k, r)$ ($\sigma _ {1} \ge \dots \ge \sigma _ {m} \gt 0 = \sigma _ {m+1} = \dots = \sigma _ {\min(k, r)}$) and $\Lambda _ {ij} = 0$ for all $i \ne j$ (when $r \gt k$, $\boldsymbol{\Lambda}$ has $r - k$ trailing zero columns corresponding to $\sigma _ {k+1} = \dots = \sigma _ {r} = 0$). *Proof*: Applying `Theorem A.3` and `Theorem A.4` to $𝑨^{\prime}𝑨 \ge 0$ (`Definition (A.12 singular values)`) yields an orthogonal matrix $𝑽 = [𝑽 _ {1}\mkern5mu 𝑽 _ {2}] \in ℝ^{r \times r}$ ($𝑽^{\prime}𝑽 = 𝑽𝑽^{\prime} = 𝑰 _ {r}$, $𝑽 _ {1} \in ℝ^{r \times m}$, $𝑽 _ {2} \in ℝ^{r \times (r-m)}$) such that $𝑽^{\prime}𝑨^{\prime}𝑨𝑽 = \mathop{\mathrm{diag}}\nolimits(\boldsymbol{\Sigma} _ {1}^{2}, 𝟎 _ {(r-m)\times(r-m)})$ where $\boldsymbol{\Sigma} _ {1} := \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}, \dots, \sigma _ {m}) \gt 0$ (if $m = 0$, $𝑨 = 𝟎$, $𝑼 = 𝑰 _ {k}$, $𝑽 = 𝑰 _ {r}$, $\boldsymbol{\Lambda} = 𝟎$ work trivially). First, $𝑽 _ {2}^{\prime}𝑨^{\prime}𝑨𝑽 _ {2} = 𝟎$ implies $\mathop{\mathrm{tr}}\nolimits((𝑨𝑽 _ {2})^{\prime}(𝑨𝑽 _ {2})) = 0$ and hence $𝑨𝑽 _ {2} = 𝟎 _ {k \times (r-m)}$. Second, setting $𝑼 _ {1} := 𝑨𝑽 _ {1}\boldsymbol{\Sigma} _ {1}^{-1} \in ℝ^{k \times m}$ gives $𝑼 _ {1}^{\prime}𝑼 _ {1} = \boldsymbol{\Sigma} _ {1}^{-1}(𝑽 _ {1}^{\prime}𝑨^{\prime}𝑨𝑽 _ {1})\boldsymbol{\Sigma} _ {1}^{-1} = \boldsymbol{\Sigma} _ {1}^{-1}\boldsymbol{\Sigma} _ {1}^{2}\boldsymbol{\Sigma} _ {1}^{-1} = 𝑰 _ {m}$; extend $𝑼 _ {1}$ via Gram–Schmidt to an orthogonal matrix $𝑼 = [𝑼 _ {1}\mkern5mu 𝑼 _ {2}] \in ℝ^{k \times k}$ ($𝑼^{\prime}𝑼 = 𝑰 _ {k}$). Then $\boldsymbol{U\Lambda V}^{\prime} = [𝑼 _ {1}\mkern5mu 𝑼 _ {2}]\bigl[\substack{\boldsymbol{\Sigma} _ {1}\cr 𝟎}\mkern4mu \substack{𝟎\cr 𝟎}\bigr]\bigl[\substack{𝑽 _ {1}^{\prime}\cr 𝑽 _ {2}^{\prime}}\bigr] = 𝑼 _ {1}\boldsymbol{\Sigma} _ {1}𝑽 _ {1}^{\prime} = 𝑨𝑽 _ {1}𝑽 _ {1}^{\prime} = 𝑨(𝑽 _ {1}𝑽 _ {1}^{\prime} + 𝑽 _ {2}𝑽 _ {2}^{\prime}) = 𝑨𝑽𝑽^{\prime} = 𝑨$.

**Note.** Section A.13 Matrix Decompositions. Source passage: Appendix_A/Appendix_A.md, lines 577-577; manuscript p. 967.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1548-L1686)
