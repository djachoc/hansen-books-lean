[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.6

**Depends on:** Definition (A.5 trace), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.8 determinant), Definition (A.8 minor cofactor and Laplace expansion), Theorem A.1, Definition (A.20 vector derivative), Result (A.5 trace of a matrix product)

**Regime.** Deterministic; conformable vectors x, a and matrices A, B (with A nonsingular and det(A) > 0 for log det(A) in part 6).

**Delivers.** Six vector and matrix derivative rules for linear forms, quadratic forms, tr(BA), and log det(A).

**Statement.**
**Theorem A.6** Properties of matrix derivatives

1. $\frac{\partial}{\partial 𝒙}\left(𝒂^{\prime} 𝒙\right)=\frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝒂\right)=𝒂$
2. $\frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝑨\right)=𝑨$ and $\frac{\partial}{\partial 𝒙^{\prime}}(𝑨 𝒙)=𝑨$
3. $\frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝑨 𝒙\right)=\left(𝑨+𝑨^{\prime}\right) 𝒙$
4. $\frac{\partial^{2}}{\partial 𝒙 \partial 𝒙^{\prime}}\left(𝒙^{\prime} 𝑨 𝒙\right)=𝑨+𝑨^{\prime}$
5. $\frac{\partial}{\partial 𝑨} \mathop{\mathrm{tr}}\nolimits(𝑩 𝑨)=𝑩^{\prime}$
6. $\frac{\partial}{\partial 𝑨} \log \mathop{\mathrm{det}}\nolimits(𝑨)=\left(𝑨^{-}\right)^{\prime}$

**Proof.**
To show part 1, note that

$$
    \frac{\partial}{\partial x _ {j}}\left(𝒂^{\prime} 𝒙\right)=\frac{\partial}{\partial x _ {j}}\left(a _ {1} x _ {1}+\cdots+a _ {k} x _ {k}\right)=a _ {j} .
$$

Thus

$$
    \frac{\partial}{\partial 𝒙}\left(𝒂^{\prime} 𝒙\right)=\left(\begin{array}{c}
    a _ {1} \cr
    \vdots \cr
    a _ {k}
    \end{array}\right)=𝒂
$$

as claimed.

For part 2, write $𝑨=\left[𝒂 _ {1}, \ldots, 𝒂 _ {m}\right]$ so that

$$
    \frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝑨\right)=\frac{\partial}{\partial 𝒙}\left[𝒙^{\prime} 𝒂 _ {1}, \ldots, 𝒙^{\prime} 𝒂 _ {m}\right]=\left[\frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝒂 _ {1}\right), \ldots, \frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝒂 _ {m}\right)\right]=\left[𝒂 _ {1}, \ldots, 𝒂 _ {m}\right]=𝑨
$$

using part 1. $\frac{\partial}{\partial 𝒙^{\prime}}(𝑨 𝒙)=𝑨$ follows by taking the transpose.

For part 3, notice $𝒙^{\prime} 𝑨 𝒙=𝒙^{\prime} 𝑨^{\prime} 𝒙$ and apply the product rule and then part 2,

$$
    \frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝑨 𝒙\right)=\frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝑰 _ {k}\right) 𝑨 𝒙+\frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝑨^{\prime}\right) 𝒙=𝑰 _ {k} 𝑨 𝒙+𝑨^{\prime} 𝒙=\left(𝑨+𝑨^{\prime}\right) 𝒙 .
$$

For part 4, applying part 3 we find

$$
    \frac{\partial^{2}}{\partial 𝒙 \partial 𝒙^{\prime}}\left(𝒙^{\prime} 𝑨𝒙\right)=\frac{\partial}{\partial 𝒙} \frac{\partial}{\partial 𝒙^{\prime}}\left(𝒙^{\prime} 𝑨𝒙\right)=\frac{\partial}{\partial 𝒙} 𝒙^{\prime}\left(𝑨+𝑨^{\prime}\right)=𝑨+𝑨^{\prime} .
$$

For part 5, recall from Section A.5 that we can write out explicitly

$$
    \mathop{\mathrm{tr}}\nolimits(𝑩 𝑨)=\sum _ {i} \sum _ {j} a _ {i j} b _ {j i} .
$$

Thus if we take the derivative with respect to $a _ {i j}$ we find

$$
    \frac{\partial}{\partial a _ {i j}} \mathop{\mathrm{tr}}\nolimits(𝑩 𝑨)=b _ {j i} .
$$

which is the $i j^{t h}$ element of $𝑩^{\prime}$, establishing part 5.

For part 6, recall Laplace's expansion

$$
    \mathop{\mathrm{det}}\nolimits 𝑨=\sum _ {j=1}^{k} a _ {i j} C _ {i j} .
$$

where $C _ {i j}$ is the $i j^{t h}$ cofactor of $𝑨$. Set $𝑪=\left(C _ {i j}\right)$. Observe that $C _ {i j}$ for $j=1, \ldots, k$ are not functions of $a _ {i j}$. Thus the derivative with respect to $a _ {i j}$ is

$$
    \frac{\partial}{\partial a _ {i j}} \log \mathop{\mathrm{det}}\nolimits(𝑨)=(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1} \frac{\partial}{\partial a _ {i j}} \mathop{\mathrm{det}}\nolimits 𝑨=(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1} C _ {i j} .
$$

Together this implies

$$
    \frac{\partial}{\partial 𝑨} \log \mathop{\mathrm{det}}\nolimits(𝑨)=(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1} 𝑪=𝑨^{-1}
$$

where the second equality is Theorem A.1.12.

**Note (printed slip).** Part 6 of the statement prints $(𝑨^{-})^{\prime}$ with the generalized-inverse superscript; read $(𝑨^{-1})^{\prime}$ for nonsingular $𝑨$ with $\mathop{\mathrm{det}}\nolimits(𝑨)\gt0$.

**Note (addendum).** In the proof of part 6, the final display writes $(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪=𝑨^{-1}$ by invoking Theorem A.1.12. Because Theorem A.1.12 omits the transpose on the cofactor matrix $𝑪$, $(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪$ actually equals $(𝑨^{-1})^{\prime}$, matching the transpose in part 6 once $𝑨^{-}$ is read as $𝑨^{-1}$.

**Note (addendum).** Mathematical completion (exact dimensions, $\log\vert\mathop{\mathrm{det}}\nolimits 𝑨\vert$ domain, and symmetric-matrix differentiation caveat): Exact conformability and open-domain hypotheses (Magnus and Neudecker (2019, Section 9.9), Magnus and Neudecker (2019, Section 9.10), and Magnus and Neudecker (2019, Theorem 8.2)): (1) $𝒙, 𝒂 \in ℝ^{k}$ ($𝒂$ constant); (2) $𝒙 \in ℝ^{k}$ with constant $𝑨 \in ℝ^{k \times m}$ in $\frac{\partial}{\partial 𝒙}(𝒙^{\prime}𝑨) = 𝑨$ and constant $𝑨 \in ℝ^{m \times k}$ in $\frac{\partial}{\partial 𝒙^{\prime}}(𝑨𝒙) = (\frac{\partial}{\partial 𝒙}(𝒙^{\prime}𝑨^{\prime}))^{\prime} = (𝑨^{\prime})^{\prime} = 𝑨$; (3 & 4) $𝒙 \in ℝ^{k}$ and constant $𝑨 \in ℝ^{k \times k}$, where entrywise $\frac{\partial}{\partial x _ {\ell}}(\sum _ {i,j=1}^{k} a _ {ij}x _ {i}x _ {j}) = \sum _ {j=1}^{k} a _ {\ell j}x _ {j} + \sum _ {i=1}^{k} a _ {i\ell}x _ {i} = ((𝑨 + 𝑨^{\prime})𝒙) _ {\ell}$ (justifying the product-rule split in the printed proof) and $\frac{\partial^{2}}{\partial x _ {\ell}\partial x _ {m}}(𝒙^{\prime}𝑨𝒙) = a _ {\ell m} + a _ {m\ell}$ gives $𝑨 + 𝑨^{\prime}$ (reducing to ${2}𝑨𝒙$ and ${2}𝑨$ when $𝑨 = 𝑨^{\prime}$); (5) *unconstrained* $𝑨 \in ℝ^{k \times r}$ and constant $𝑩 \in ℝ^{r \times k}$ (equivalently $\frac{\partial}{\partial 𝑨}\mathop{\mathrm{tr}}\nolimits(𝑨𝑩) = 𝑩^{\prime}$ by `Result (A.5 trace of a matrix product)`); (6) *unconstrained* $𝑨 \in ℝ^{k \times k}$ on the open set $\lbrace 𝑨 \in ℝ^{k \times k} : \mathop{\mathrm{det}}\nolimits(𝑨) \gt 0\rbrace$ (continuous since $\mathop{\mathrm{det}}\nolimits$ is a polynomial), where the corrected formula is $\frac{\partial}{\partial 𝑨}\log\mathop{\mathrm{det}}\nolimits(𝑨) = (𝑨^{-1})^{\prime}$ via $(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪 = ((\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪^{\prime})^{\prime} = (𝑨^{-1})^{\prime}$ (see printed-slip notes and addenda); more generally, on the full open set $\lbrace 𝑨 \in ℝ^{k \times k} : \mathop{\mathrm{det}}\nolimits(𝑨) \ne 0\rbrace$, $\frac{\partial}{\partial 𝑨}\log\vert\mathop{\mathrm{det}}\nolimits(𝑨)\vert = (𝑨^{-1})^{\prime}$ holds on both connected components $\mathop{\mathrm{det}}\nolimits 𝑨 \gt 0$ and $\mathop{\mathrm{det}}\nolimits 𝑨 \lt 0$ since $\frac{\partial}{\partial a _ {ij}}\log(-\mathop{\mathrm{det}}\nolimits 𝑨) = (-\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}(-C _ {ij}) = (\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}C _ {ij}$. **Symmetric-argument caveat** (Magnus and Neudecker (2019, Section 15.4)): Parts 5 and 6 treat all entries $a _ {i j}$ of $𝑨$ as independent variables; if $𝑨 = 𝑨^{\prime} \in ℝ^{k \times k}$ is *constrained to be symmetric* ($a _ {ji} \equiv a _ {ij}$, $k(k+1)/2$ free variables in $\mathop{\mathrm{vech}}\nolimits(𝑨)$ with $\mathop{\mathrm{vec}}\nolimits(𝑨) = 𝑫 _ {k}\mathop{\mathrm{vech}}\nolimits(𝑨){}$), chain-rule differentiation with respect to the distinct free coordinates $a _ {i j}$ ($i \le j$) doubles off-diagonal derivatives: $\frac{\partial}{\partial a _ {ii}}\mathop{\mathrm{tr}}\nolimits(𝑩𝑨) = b _ {ii}$ and $\frac{\partial}{\partial a _ {ij}}\mathop{\mathrm{tr}}\nolimits(𝑩𝑨) = b _ {ji} + b _ {ij}$ for $i \lt j$ (i.e., $𝑩 + 𝑩^{\prime} - \mathop{\mathrm{diag}}\nolimits(b _ {11}, \dots, b _ {kk}){}$), and $\frac{\partial}{\partial a _ {ii}}\log\vert\mathop{\mathrm{det}}\nolimits(𝑨)\vert = (𝑨^{-1}) _ {ii}$ while $\frac{\partial}{\partial a _ {ij}}\log\vert\mathop{\mathrm{det}}\nolimits(𝑨)\vert = 2(𝑨^{-1}) _ {ij}$ for $i \lt j$ (i.e., $2𝑨^{-1} - \mathop{\mathrm{diag}}\nolimits((𝑨^{-1}) _ {11}, \dots, (𝑨^{-1}) _ {kk})$, or in differential form $\mathrm{d}\log\vert\mathop{\mathrm{det}}\nolimits(𝑨)\vert = \mathop{\mathrm{tr}}\nolimits(𝑨^{-1}\mathrm{d}𝑨) = (\mathrm{d}\mathop{\mathrm{vech}}\nolimits 𝑨)^{\prime}𝑫 _ {k}^{\prime}\mathop{\mathrm{vec}}\nolimits(𝑨^{-1}){}$).

**Note.** The element-by-element derivations of parts 1 through 6 ('To show part 1, note that ...' through 'where the second equality is Theorem A.1.12.') immediately follow the theorem statement. Section A.20 Matrix Calculus. Source passage: Appendix_A/Appendix_A.md, lines 941-948; proof lines 950-1020; manuscript p. 974-975.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1796-L1882)
