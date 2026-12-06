[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.15 generalized extrema of quadratic forms)

**Depends on:** Definition (A.5 trace), Definition (A.8 determinant), Definition (A.10 positive semi-definite and positive definite matrices), Definition (A.14 generalized eigenvalues and eigenvectors), Result (A.14 properties of generalized eigenvalues and eigenvectors), Result (A.15 quadratic form and trace extrema), Result (A.15 determinant extrema of quadratic forms)

**Regime.** Deterministic; k x k real symmetric matrices A and B with B > 0 (and A > 0 for the determinant extrema), ordered generalized eigenvalues mu_1 >= ... >= mu_k, and B-orthonormal generalized eigenvectors v_1, ..., v_k.

**Delivers.** Generalized Rayleigh-quotient, trace, and determinant-ratio extrema in terms of generalized eigenvalues mu_i and generalized eigenvectors v_i.

**Statement.**
Let $𝑨$ and $𝑩$ be $k \times k$ real symmetric matrices with $𝑩\gt0$. Let $\mu _ {1} \geq \cdots \geq \mu _ {k}$ be the ordered generalized eigenvalues of $𝑨$ with respect to $𝑩$ and $𝒗 _ {1}, \ldots, 𝒗 _ {k}$ the associated ordered eigenvectors.

- $\max _ {𝒙^{\prime} 𝑩 𝒙=1} 𝒙^{\prime} 𝑨𝒙=\max _ {𝒙} \frac{𝒙^{\prime} 𝑨𝒙}{𝒙^{\prime} 𝒙}=\mu _ {1}$. The solution is $𝒙=𝒗 _ {1}$.
- $\min _ {𝒙^{\prime} 𝑩 𝒙=1} 𝒙^{\prime} 𝑨𝒙=\min _ {𝒙} \frac{𝒙^{\prime} 𝑨𝒙}{𝒙^{\prime} 𝒙}=\mu _ {k}$. The solution is $𝒙=𝒗 _ {k}$.

- $\max _ {𝑿^{\prime} 𝑩 𝑿=𝑰 _ {\ell}} \mathop{\mathrm{tr}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)=\max _ {𝑿} \mathop{\mathrm{tr}}\nolimits\left(\left(𝑿^{\prime} 𝑩 𝑿\right)^{-1} 𝑿^{\prime} 𝑨 𝑿\right)=\sum _ {i=1}^{\ell} \mu _ {i}$.
  The solution is $𝑿=\left[𝒗 _ {1}, \ldots, 𝒗 _ {\ell}\right]$.
- $\min _ {𝑿^{\prime} 𝑩 𝑿=𝑰 _ {\ell}} \mathop{\mathrm{tr}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)=\min _ {𝑿} \mathop{\mathrm{tr}}\nolimits\left(\left(𝑿^{\prime} 𝑩 𝑿\right)^{-1} 𝑿^{\prime} 𝑨 𝑿\right)=\sum _ {i=1}^{\ell} \mu _ {k-i+1}$.
  The solution is $𝑿=\left[𝒗 _ {k-\ell+1}, \ldots, 𝒗 _ {k}\right]$.

Suppose as well that $𝑨\gt0$.

- $\max _ {𝑿^{\prime} 𝑩 𝑿=𝑰 _ {\ell}} \mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)=\max _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑩 𝑿\right)}=\prod _ {i=1}^{\ell} \mu _ {i}$.
  The solution is $𝑿=\left[𝒗 _ {1}, \ldots, 𝒗 _ {\ell}\right]$.
- $\min _ {𝑿^{\prime} 𝑩 𝑿=𝑰 _ {\ell}} \mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)=\min _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑩 𝑿\right)}=\prod _ {i=1}^{\ell} \mu _ {k-i+1}$.
  The solution is $𝑿=\left[𝒗 _ {k-\ell+1}, \ldots, 𝒗 _ {k}\right]$.
- $\max _ {𝑿^{\prime} 𝑩 𝑿=𝑰 _ {\ell}} \mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime}(𝑰-𝑨) 𝑿\right)=\max _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime}(𝑰-𝑨) 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑩 𝑿\right)}=\prod _ {i=1}^{\ell}\left(1-\mu _ {k-i+1}\right)$.
  The solution is $𝑿=\left[𝒗 _ {k-\ell+1}, \ldots, 𝒗 _ {k}\right]$.
- $\min _ {𝑿^{\prime} 𝑩 𝑿=𝑰 _ {\ell}} \mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime}(𝑰-𝑨) 𝑿\right)=\min _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime}(𝑰-𝑨) 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑩 𝑿\right)}=\prod _ {i=1}^{\ell}\left(1-\mu _ {i}\right)$.
  The solution is $𝑿=\left[𝒗 _ {1}, \ldots, 𝒗 _ {\ell}\right]$.

**Proof.** Not proved in source.

**Note (printed slip).** In the first two bullet items, the denominators of the unconstrained Rayleigh quotients print $𝒙^{\prime}𝒙$; read $𝒙^{\prime}𝑩𝒙$.

**Note (addendum).** In the final two bullet items, $\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}(𝑰-𝑨)𝑿)$ is printed where the generalized eigenvalue shift $(𝑩-𝑨)𝒗=𝑩𝒗(1-\mu)$ of Section A.14 requires $\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}(𝑩-𝑨)𝑿)$ (for $k=\ell=1$ with $A=2$ and $B=4$, $\mu _ 1=1/2$ and $(1-A)/B=-1/4\neq 1-\mu _ 1$), together with $𝑩-𝑨\gt0$ when ${\ell\geq 2}$.

**Note (addendum).** Mathematical completion (omitted proof of generalized Rayleigh, trace, and determinant extrema): Assume $1 \le \ell \le k$, symmetric $𝑨, 𝑩 \in ℝ^{k \times k}$ with $𝑩 \gt 0$, $𝒙 \in ℝ^{k} \setminus \lbrace 𝟎\rbrace$, and $\mathop{\mathrm{rank}}\nolimits(𝑿) = \ell$ for unconstrained $𝑿 \in ℝ^{k \times \ell}$ (so $𝑿^{\prime}𝑩𝑿 \gt 0$ by `Theorem A.4` item 1). *Proof*: Let $𝑩^{1/2} \gt 0$ be the symmetric positive definite square root of $𝑩$ (`Definition (A.13 matrix square root)`), and set $𝑺 := 𝑩^{-1/2}𝑨𝑩^{-1/2} = 𝑺^{\prime}$. By `Result (A.14 properties of generalized eigenvalues and eigenvectors)`, $𝑺 = 𝑯𝑴𝑯^{\prime}$ where $𝑴 = \mathop{\mathrm{diag}}\nolimits(\mu _ {1}, \dots, \mu _ {k})$ ($\mu _ {1} \ge \dots \ge \mu _ {k}$) and $𝑽 = [𝒗 _ {1}, \dots, 𝒗 _ {k}] = 𝑩^{-1/2}𝑯$ satisfies $𝑽^{\prime}𝑩𝑽 = 𝑰 _ {k}$. Under the nonsingular bijections $𝒚 := 𝑩^{1/2}𝒙 \in ℝ^{k} \setminus \lbrace 𝟎\rbrace$ and $𝒀 := 𝑩^{1/2}𝑿 \in ℝ^{k \times \ell}$ (preserving $\mathop{\mathrm{rank}}\nolimits(𝒀) = \ell$), we have $𝒙^{\prime}𝑩𝒙 = 𝒚^{\prime}𝒚$, $𝒙^{\prime}𝑨𝒙 = 𝒚^{\prime}𝑺𝒚$, $𝑿^{\prime}𝑩𝑿 = 𝒀^{\prime}𝒀$, and $𝑿^{\prime}𝑨𝑿 = 𝒀^{\prime}𝑺𝒀$. Applying `Result (A.15 quadratic form and trace extrema)` to $(𝑺, 𝒚, 𝒀)$ yields bullets 1–4 (with corrected Rayleigh denominator $𝒙^{\prime}𝑩𝒙$; see printed-slip note), attained at $𝒙 = 𝑩^{-1/2}𝒉 _ {1} = 𝒗 _ {1}$ (resp. $𝒗 _ {k}$) and $𝑿 = 𝑩^{-1/2}[𝒉 _ {1}, \dots, 𝒉 _ {\ell}] = [𝒗 _ {1}, \dots, 𝒗 _ {\ell}]$ (resp. $[𝒗 _ {k-\ell+1}, \dots, 𝒗 _ {k}]$). When $𝑨 \ge 0$ (in particular when $𝑨 \gt 0$), item 1 of `Theorem A.4` gives $𝑺 \ge 0$, so applying `Result (A.15 determinant extrema of quadratic forms)` to $(𝑺, 𝒀)$ yields bullets 5–6; for the corrected shift $𝑩 - 𝑨$ under $𝑩 - 𝑨 \ge 0$ when ${\ell \ge 2}$ (see addendum), $𝑩^{-1/2}(𝑩 - 𝑨)𝑩^{-1/2} = 𝑰 _ {k} - 𝑺 \ge 0$, so `Result (A.15 determinant extrema of quadratic forms)` applied to $𝑰 _ {k} - 𝑺$ yields bullets 7–8.

**Note.** Section A.15 Extrema of Quadratic Forms. Source passage: Appendix_A/Appendix_A.md, lines 701-720; manuscript p. 969-970.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L2820-L3119)
