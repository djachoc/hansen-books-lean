[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.15 quadratic form and trace extrema)

**Depends on:** Definition (A.5 trace), Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Definition (A.9 characteristic equation eigenvalues and eigenvectors), Theorem A.3

**Regime.** Deterministic; k x k real symmetric matrix A with ordered eigenvalues lambda_1 >= ... >= lambda_k and orthonormal eigenvectors h_1, ..., h_k.

**Delivers.** Rayleigh-quotient extrema lambda_1 and lambda_k of x'Ax/x'x and multivariate trace extrema sum\_{i=1}^ell lambda_i and sum\_{i=1}^ell lambda\_{k-i+1} with their eigenvector solutions.

**Statement.**
Let $𝑨$ denote a $k \times k$ real symmetric matrix. Let $\lambda _ {1} \geq \cdots \geq \lambda _ {k}$ be the ordered eigenvalues of $𝑨$ and $𝒉 _ {1}, \ldots, 𝒉 _ {k}$ the associated ordered eigenvectors.

We start with results for the extrema of $𝒙^{\prime} 𝑨 𝒙$. Throughout this Section when we refer to the "solution" of an extremum problem it is the solution to the normalized expression.

- $\max _ {𝒙^{\prime} 𝒙=1} 𝒙^{\prime} 𝑨 𝒙=\max _ {𝒙} \frac{𝒙^{\prime} 𝑨 𝒙}{𝒙^{\prime} 𝒙}=\lambda _ {1}$. The solution is $𝒙=𝒉 _ {1}$. (That is, the maximizer of $𝒙^{\prime} 𝑨 𝒙$ over $𝒙^{\prime} 𝒙=1$.)
- $\min _ {𝒙^{\prime} 𝒙=1} 𝒙^{\prime} 𝑨𝒙=\min _ {𝒙} \frac{𝒙^{\prime} 𝑨𝒙}{𝒙^{\prime} 𝒙}=\lambda _ {k}$. The solution is $𝒙=𝒉 _ {k}$.

Multivariate generalizations can involve either the trace or the determinant.

- $\max _ {𝑿^{\prime} 𝑿=𝑰 _ {\ell}} \mathop{\mathrm{tr}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)=\max _ {𝑿} \mathop{\mathrm{tr}}\nolimits\left(\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑨 𝑿\right)=\sum _ {i=1}^{\ell} \lambda _ {i}$.
  The solution is $𝑿=\left[𝒉 _ {1}, \ldots, 𝒉 _ {\ell}\right]$.
- $\min _ {𝑿^{\prime} 𝑿=𝑰 _ {\ell}} \mathop{\mathrm{tr}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)=\min _ {𝑿} \mathop{\mathrm{tr}}\nolimits\left(\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑨 𝑿\right)=\sum _ {i=1}^{\ell} \lambda _ {k-i+1}$.
  The solution is $𝑿=\left[𝒉 _ {k-\ell+1}, \ldots, 𝒉 _ {k}\right]$.

**Proof.** Not proved in source. The book says: "For a proof see Theorem 11.13 of Magnus and Neudecker (2019)."

**Note (addendum).** Mathematical completion (domain restrictions and self-contained proof of Rayleigh–Ritz and Ky Fan trace extrema): Assume $1 \le \ell \le k$ and $𝑨 = 𝑨^{\prime} \in ℝ^{k \times k}$ with $𝑨 = \boldsymbol{H\Lambda H}^{\prime}$, $𝑯^{\prime}𝑯 = 𝑰 _ {k}$, and $\lambda _ {1} \ge \dots \ge \lambda _ {k}$ (`Theorem A.3`; Horn and Johnson (2012, Theorem 4.2.2) and Magnus and Neudecker (2019, Theorem 11.13)). In the unconstrained quotients, $𝒙$ must range over $ℝ^{k} \setminus \lbrace 𝟎\rbrace$ ($𝒙^{\prime}𝒙 \gt 0$) and $𝑿 \in ℝ^{k \times \ell}$ must range over matrices of full column rank $\ell$ (so $𝑿^{\prime}𝑿 \gt 0$ is invertible by `Theorem A.4` item 1); note also that 'the solution' is unique only up to orthogonal transformations ($\pm 𝒉 _ {1}$, or $𝑿 = [𝒉 _ {1}, \dots, 𝒉 _ {\ell}]𝑸$ for any $𝑸^{\prime}𝑸 = 𝑰 _ {\ell}$, when $\lambda _ {\ell} \gt \lambda _ {\ell+1}$; in general the maximizers are exactly the $𝑿$ with $𝑿^{\prime}𝑿 = 𝑰 _ {\ell}$ whose column space contains every eigenvector with eigenvalue $\gt \lambda _ {\ell}$ and lies in the span of the eigenvectors with eigenvalue $\ge \lambda _ {\ell}$, so for $𝑨 = \mathop{\mathrm{diag}}\nolimits(3, 1, 1, 0)$ and $\ell = 2$ the frame $[𝒆 _ {1}, 𝒆 _ {3}]$ is optimal but $[𝒆 _ {2}, 𝒆 _ {3}]$ is not). *Proof*: (1) *Normalization equivalence*: For $𝒙 \ne 𝟎$, $\tilde{𝒙} := 𝒙/\Vert 𝒙\Vert$ satisfies $\tilde{𝒙}^{\prime}\tilde{𝒙} = 1$ and $\frac{𝒙^{\prime}𝑨𝒙}{𝒙^{\prime}𝒙} = \tilde{𝒙}^{\prime}𝑨\tilde{𝒙}$; for full-column-rank $𝑿 \in ℝ^{k \times \ell}$, setting $𝑮 := (𝑿^{\prime}𝑿)^{1/2} \gt 0$ (`Definition (A.13 matrix square root)`) and $\tilde{𝑿} := 𝑿𝑮^{-1}$ gives $\tilde{𝑿}^{\prime}\tilde{𝑿} = 𝑰 _ {\ell}$ and, by `Result (A.5 trace of a matrix product)`, $\mathop{\mathrm{tr}}\nolimits((𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝑨𝑿) = \mathop{\mathrm{tr}}\nolimits(𝑮^{-2}𝑿^{\prime}𝑨𝑿) = \mathop{\mathrm{tr}}\nolimits(\tilde{𝑿}^{\prime}𝑨\tilde{𝑿})$. (2) *Vector Rayleigh–Ritz (*$\ell = 1$): For $𝒙^{\prime}𝒙 = 1$, $𝒚 := 𝑯^{\prime}𝒙$ satisfies $\sum _ {i=1}^{k} y _ {i}^{2} = 1$ and $𝒙^{\prime}𝑨𝒙 = \sum _ {i=1}^{k} \lambda _ {i}y _ {i}^{2} \in [\lambda _ {k}\sum _ {i=1}^{k} y _ {i}^{2}, \lambda _ {1}\sum _ {i=1}^{k} y _ {i}^{2}] = [\lambda _ {k}, \lambda _ {1}]$, attained at $𝒙 = 𝒉 _ {k}$ and $𝒙 = 𝒉 _ {1}$. (3) *Multivariate trace extrema*: Given $𝑿^{\prime}𝑿 = 𝑰 _ {\ell}$, set $𝒀 := 𝑯^{\prime}𝑿 \in ℝ^{k \times \ell}$ ($𝒀^{\prime}𝒀 = 𝑰 _ {\ell}$) and extend $𝒀$ via Gram–Schmidt to an orthogonal matrix $[𝒀\mkern5mu 𝒁] \in ℝ^{k \times k}$, so $𝒀𝒀^{\prime} + 𝒁𝒁^{\prime} = 𝑰 _ {k}$. The diagonal weights $w _ {i} := (𝒀𝒀^{\prime}) _ {ii} = \sum _ {j=1}^{\ell} Y _ {ij}^{2}$ satisfy $0 \le w _ {i} = 1 - (𝒁𝒁^{\prime}) _ {ii} \le 1$ ($1 \le i \le k$) and $\sum _ {i=1}^{k} w _ {i} = \mathop{\mathrm{tr}}\nolimits(𝒀𝒀^{\prime}) = \mathop{\mathrm{tr}}\nolimits(𝒀^{\prime}𝒀) = \ell$, while $\mathop{\mathrm{tr}}\nolimits(𝑿^{\prime}𝑨𝑿) = \mathop{\mathrm{tr}}\nolimits(\boldsymbol{\Lambda YY}^{\prime}) = \sum _ {i=1}^{k} \lambda _ {i}w _ {i}$. Since $\lambda _ {i} \ge \lambda _ {\ell}$ with $1 - w _ {i} \ge 0$ for $i \le \ell$ and $\lambda _ {i} \le \lambda _ {\ell}$ with $w _ {i} \ge 0$ for $i \gt \ell$, we obtain $\sum _ {i=1}^{\ell} \lambda _ {i} - \sum _ {i=1}^{k} \lambda _ {i}w _ {i} = \sum _ {i=1}^{\ell} \lambda _ {i}(1 - w _ {i}) - \sum _ {i=\ell+1}^{k} \lambda _ {i}w _ {i} \ge \lambda _ {\ell}(\sum _ {i=1}^{\ell}(1 - w _ {i}) - \sum _ {i=\ell+1}^{k} w _ {i}) = \lambda _ {\ell}(\ell - \ell) = 0$, attained at $𝑿 = [𝒉 _ {1}, \dots, 𝒉 _ {\ell}]$ ($w _ {1} = \dots = w _ {\ell} = 1$); applying this maximum to $-𝑨$ (eigenvalues $-\lambda _ {k} \ge \dots \ge -\lambda _ {1}$) yields $\min _ {𝑿^{\prime}𝑿=𝑰 _ {\ell}}\mathop{\mathrm{tr}}\nolimits(𝑿^{\prime}𝑨𝑿) = \sum _ {i=1}^{\ell} \lambda _ {k-i+1}$ at $𝑿 = [𝒉 _ {k-\ell+1}, \dots, 𝒉 _ {k}]$.

**Note.** Section A.15 Extrema of Quadratic Forms. Source passage: Appendix_A/Appendix_A.md, lines 674-686; manuscript p. 969.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L2415-L2627)
