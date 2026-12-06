[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.13 Jordan matrix decomposition)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.9 characteristic equation eigenvalues and eigenvectors)

**Regime.** Deterministic; k x k real matrix A.

**Delivers.** Jordan decomposition A = P J P^{-1} with block-diagonal Jordan normal form J and Jordan blocks J_i of the form (A.7).

**Statement.**
**Jordan Matrix Decomposition**: If $𝑨$ is $k \times k$ then $𝑨=𝑷 𝑱 𝑷^{-1}$ where $𝑱$ takes the **Jordan normal form**. The latter is a block diagonal matrix $𝑱=\mathop{\mathrm{diag}}\nolimits\left\lbrace 𝑱 _ {1}, \ldots, 𝑱 _ {r}\right\rbrace$ where $r$ is the number of distinct eigenvalues of $𝑨$. The **Jordan blocks** $𝑱 _ {i}$ are $m _ {i} \times m _ {i}$ where $m _ {i}$ is the multiplicity of $\lambda _ {i}$ (number of eigenvalues equalling $\lambda _ {i}$ ) and take the form

$$
    𝑱 _ {i}=\left[\begin{array}{ccc}
    \lambda _ {i} & 1 & 0 \cr
    0 & \lambda _ {i} & 1 \cr
    0 & 0 & \lambda _ {i}
    \end{array}\right] \qquad (\text{A.7})
$$

illustrated here for $m _ {i}=3$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (correction of Jordan block-count statement, complex field requirement, and omitted proof): Two essential mathematical corrections to the printed description (Horn and Johnson (2012, Theorem 3.1.11) and Magnus and Neudecker (2019, Theorem 1.14)): (1) *Multiple Jordan blocks per distinct eigenvalue*: A distinct eigenvalue $\lambda _ {i}$ of algebraic multiplicity $m _ {i}$ does **not** in general correspond to a single $m _ {i} \times m _ {i}$ Jordan block of the form (A.7) (counterexample: $𝑨 = 𝑰 _ {2}$ has $r = 1$ distinct eigenvalue $\lambda _ {1} = 1$ of multiplicity $m _ {1} = 2$, yet $𝑷\bigl[\substack{1\cr 0}\mkern4mu \substack{1\cr 1}\bigr]𝑷^{-1} \ne 𝑰 _ {2}$ for every nonsingular $𝑷$); instead, each distinct eigenvalue $\lambda _ {i}$ contributes $g _ {i} := \dim\ker(𝑨 - \lambda _ {i}𝑰 _ {k}) \in \lbrace1, \dots, m _ {i}\rbrace$ (its *geometric* multiplicity) Jordan blocks $𝑱 _ {i,1}, \dots, 𝑱 _ {i,g _ {i}}$ of sizes $s _ {i,1} + \dots + s _ {i,g _ {i}} = m _ {i}$, each taking the bidiagonal form (A.7) (reducing to $[\lambda _ {i}]$ when $s _ {i,\ell} = 1$). (2) *Complex factors*: Even for real $𝑨 \in ℝ^{k \times k}$, $𝑷, 𝑱 \in ℂ^{k \times k}$ are complex whenever $𝑨$ has non-real eigenvalues (e.g., $\bigl[\substack{0\cr 1}\mkern4mu \substack{-1\cr 0}\bigr]$; over $ℝ$, conjugate pairs instead form ${2 \times 2}$ blocks $\bigl[\substack{a\cr -b}\mkern4mu \substack{b\cr a}\bigr]$ in the real Jordan form, Horn and Johnson (2012, Theorem 3.4.1.5)). *Proof sketch over* $ℂ$: Factor $p _ {𝑨}(\lambda) = \prod _ {i=1}^{r}(\lambda - \lambda _ {i})^{m _ {i}}$ ($\lambda _ {i}$ distinct). Because $q _ {i}(t) := \prod _ {j \ne i}(t - \lambda _ {j})^{m _ {j}}$ are globally coprime, Bézout's identity yields polynomials $u _ {i}$ with $\sum _ {i=1}^{r} u _ {i}(t)q _ {i}(t) = 1$; by Cayley–Hamilton (Magnus and Neudecker (2019, Theorem 1.10)), $(𝑨 - \lambda _ {i}𝑰 _ {k})^{m _ {i}}q _ {i}(𝑨) = p _ {𝑨}(𝑨) = 𝟎$, so the commuting projectors $𝑬 _ {i} := u _ {i}(𝑨)q _ {i}(𝑨)$ decompose $ℂ^{k} = \bigoplus _ {i=1}^{r} V _ {i}$ into $𝑨$-invariant generalized eigenspaces $V _ {i} = \ker((𝑨 - \lambda _ {i}𝑰 _ {k})^{m _ {i}})$ of dimension $m _ {i}$ on which $𝑵 _ {i} := (𝑨 - \lambda _ {i}𝑰 _ {k})\vert _ {V _ {i}}$ is nilpotent ($𝑵 _ {i}^{m _ {i}} = 𝟎$). On each $V _ {i}$, decomposing $\ker(𝑵 _ {i}^{s})$ step-by-step from $s = m _ {i}$ down to ${1}$ extracts cyclic chains $(𝑵 _ {i}^{s-1}𝒘, \dots, 𝑵 _ {i}𝒘, 𝒘)$ in each of which $𝑵 _ {i} + \lambda _ {i}𝑰$ has the matrix (A.7), uniquely up to block order since the number of blocks of size $\ge s$ equals $\mathop{\mathrm{rank}}\nolimits((𝑨 - \lambda _ {i}𝑰 _ {k})^{s-1}) - \mathop{\mathrm{rank}}\nolimits((𝑨 - \lambda _ {i}𝑰 _ {k})^{s})$ (Horn and Johnson (2012, Lemma 3.1.18)).

**Note.** Section A.13 Matrix Decompositions. Source passage: Appendix_A/Appendix_A.md, lines 583-593; manuscript p. 967.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L590-L950)
