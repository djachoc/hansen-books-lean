[Econometrics: records](../README.md) / [`ch03`](README.md)

### Result (3.11 projection fixes the regressor space)

**Depends on:** Definition (3.11 projection and hat matrix)

**Regime.** Deterministic full-column-rank design and a matrix in its column space.

**Delivers.** Projection leaves every linear combination of regressor columns unchanged.

**Statement.**
More generally, for any matrix $𝒁$ which can be written as $𝒁=𝑿 \boldsymbol{\Gamma}$ for some matrix $\boldsymbol{\Gamma}$ (we say that $𝒁$ lies in the **range space** of $𝑿$ ), then

$$
    𝑷 𝒁=𝑷 𝑿 \boldsymbol{\Gamma}=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿 \boldsymbol{\Gamma}=𝑿 \boldsymbol{\Gamma}=𝒁 .
$$

As an important example, if we partition the matrix $𝑿$ into two matrices $𝑿 _ {1}$ and $𝑿 _ {2}$ so that $𝑿=$ $\left[𝑿 _ {1} \quad 𝑿 _ {2}\right]$ then $𝑷 𝑿 _ {1}=𝑿 _ {1}$. (See Exercise 3.7.)

**Proof.**
Observe that

$$
    𝑷 𝑿=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿=𝑿 .
$$

This is a property of a **projection matrix**.

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$, $𝑿 \in ℝ^{n \times k}$ with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $𝒁 \in ℝ^{n \times m}$ ($m \ge 1$). In fact, $𝑷𝒁 = 𝒁$ holds **if and only if** $\mathop{\mathrm{col}}\nolimits(𝒁) \subseteq \mathop{\mathrm{col}}\nolimits(𝑿)$ (i.e., $𝒁 = 𝑿\boldsymbol{\Gamma}$ for some $\boldsymbol{\Gamma} \in ℝ^{k \times m}$): sufficiency is the printed chain $𝑷(𝑿\boldsymbol{\Gamma}) = (𝑷𝑿)\boldsymbol{\Gamma} = 𝑿\boldsymbol{\Gamma}$, while conversely $𝑷𝒁 = 𝒁$ explicitly exhibits $𝒁 = 𝑿\boldsymbol{\Gamma}$ with $\boldsymbol{\Gamma} := (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒁$. For a conformal column partition $𝑿 = [𝑿 _ {1}\mkern5mu 𝑿 _ {2}]$ ($𝑿 _ {1} \in ℝ^{n \times k _ {1}}$, $𝑿 _ {2} \in ℝ^{n \times k _ {2}}$, $k _ {1} + k _ {2} = k$), taking $\boldsymbol{\Gamma} = \bigl[\substack{𝑰 _ {k _ {1}}\cr 𝟎 _ {k _ {2} \times k _ {1}}}\bigr]$ gives $𝑿\boldsymbol{\Gamma} = 𝑿 _ {1}$ and thus $𝑷𝑿 _ {1} = 𝑿 _ {1}$ (and similarly $𝑷𝑿 _ {2} = 𝑿 _ {2}$).

**Note.** The first displayed product in Section 3.11 proves the identity on the design matrix. The statement extends it to a matrix in the range space. Section 3.11 Projection Matrix. Source passage: Ch_03/Ch_03.md, lines 541-547; proof lines 534-540; manuscript p. 73.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L511-L542). Also: [`result_3_11_projection_fixes_regressor_space_iff`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L544-L554)
