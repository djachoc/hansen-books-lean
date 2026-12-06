[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.5 trace of a matrix product)

**Depends on:** Definition (A.4 matrix multiplication), Definition (A.5 trace)

**Regime.** Deterministic; conformable k x r matrix A and r x k matrix B.

**Delivers.** Cyclic invariance of the trace of a two-matrix product: tr(AB) = tr(BA).

**Statement.**
Also, for $k \times r 𝑨$ and $r \times k 𝑩$ we have

$$
    \mathop{\mathrm{tr}}\nolimits(𝑨 𝑩)=\mathop{\mathrm{tr}}\nolimits(𝑩 𝑨) . \qquad (\text{A.1})
$$

**Proof.**
Indeed,

$$
    \begin{aligned}
    \mathop{\mathrm{tr}}\nolimits(𝑨𝑩) & =\mathop{\mathrm{tr}}\nolimits\left[\begin{array}{cccc}
    𝒂 _ {1}^{\prime} 𝒃 _ {1} & 𝒂 _ {1}^{\prime} 𝒃 _ {2} & \cdots & 𝒂 _ {1}^{\prime} 𝒃 _ {k} \cr
    𝒂 _ {2}^{\prime} 𝒃 _ {1} & 𝒂 _ {2}^{\prime} 𝒃 _ {2} & \cdots & 𝒂 _ {2}^{\prime} 𝒃 _ {k} \cr
    \vdots & \vdots & & \vdots \cr
    𝒂 _ {k}^{\prime} 𝒃 _ {1} & 𝒂 _ {k}^{\prime} 𝒃 _ {2} & \cdots & 𝒂 _ {k}^{\prime} 𝒃 _ {k}
    \end{array}\right] \cr
    & =\sum _ {i=1}^{k} 𝒂 _ {i}^{\prime} 𝒃 _ {i} \cr
    & =\sum _ {i=1}^{k} 𝒃 _ {i}^{\prime} 𝒂 _ {i} \cr
    & =\mathop{\mathrm{tr}}\nolimits(𝑩 𝑨) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (valid proof of (A.1) and multi-factor cyclic invariance): Assume $k, r \ge 1$, $𝑨 = (a _ {i\ell}) \in ℝ^{k \times r}$, and $𝑩 = (b _ {\ell i}) \in ℝ^{r \times k}$ (`Matrix.trace_mul_comm` in `Mathlib`). In the printed derivation, $𝒂 _ {1}^{\prime}, \dots, 𝒂 _ {k}^{\prime} \in ℝ^{1 \times r}$ are the $k$ rows of $𝑨$ and $𝒃 _ {1}, \dots, 𝒃 _ {k} \in ℝ^{r \times 1}$ are the $k$ columns of $𝑩$, so $𝑩𝑨 \in ℝ^{r \times r}$ has dimension $r \times r$ (not $k \times k$) and its $(\ell, \ell)$ diagonal entry is $\sum _ {i=1}^{k} b _ {\ell i}a _ {i\ell}$ rather than $𝒃 _ {i}^{\prime}𝒂 _ {i}$; bridging the final equality explicitly via interchange of finite sums gives $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩) = \sum _ {i=1}^{k} 𝒂 _ {i}^{\prime}𝒃 _ {i} = \sum _ {i=1}^{k}\sum _ {\ell=1}^{r} a _ {i\ell}b _ {\ell i} = \sum _ {\ell=1}^{r}\sum _ {i=1}^{k} b _ {\ell i}a _ {i\ell} = \sum _ {\ell=1}^{r} (𝑩𝑨) _ {\ell\ell} = \mathop{\mathrm{tr}}\nolimits(𝑩𝑨)$. Iterating (A.1) yields cyclic invariance $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩𝑪) = \mathop{\mathrm{tr}}\nolimits(𝑨(𝑩𝑪)) = \mathop{\mathrm{tr}}\nolimits((𝑩𝑪)𝑨) = \mathop{\mathrm{tr}}\nolimits(𝑪𝑨𝑩)$ for conformable $𝑨 \in ℝ^{k \times r}, 𝑩 \in ℝ^{r \times s}, 𝑪 \in ℝ^{s \times k}$, whereas non-cyclic permutations fail in general: for $𝑨 = \bigl[\substack{0\cr 0}\mkern4mu \substack{1\cr 0}\bigr]$, $𝑩 = \bigl[\substack{0\cr 1}\mkern4mu \substack{0\cr 0}\bigr]$, and $𝑪 = \bigl[\substack{1\cr 0}\mkern4mu \substack{0\cr 0}\bigr]$, $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩𝑪) = 1 \ne 0 = \mathop{\mathrm{tr}}\nolimits(𝑨𝑪𝑩)$.

**Note.** The derivation ('Indeed, ...') immediately follows (A.1). Section A.5 Trace. Source passage: Appendix_A/Appendix_A.md, lines 235-239; proof lines 241-255; manuscript p. 961.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L36-L42)
