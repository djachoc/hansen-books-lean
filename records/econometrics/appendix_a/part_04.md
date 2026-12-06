[Econometrics: records](../README.md) / [`appendix_a`](../appendix_a.md) / part 4 of 6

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

---

### Definition (A.14 generalized eigenvalues and eigenvectors)

**Depends on:** Definition (A.8 determinant), Definition (A.9 characteristic equation eigenvalues and eigenvectors)

**Statement.**
Let $𝑨$ and $𝑩$ be $k \times k$ matrices. The generalized characteristic equation is

$$
    \mathop{\mathrm{det}}\nolimits(\mu 𝑩-𝑨)=0 .
$$

The solutions $\mu$ are known as **generalized eigenvalues** of $𝑨$ with respect to $𝑩$. Associated with each generalized eigenvalue $\mu$ is a **generalized eigenvector** $𝒗$ which satisfies

$$
    𝑨 𝒗=𝑩 𝒗 \mu .
$$

They are typically normalized so that $𝒗^{\prime} 𝑩 𝒗=1$ and thus $\mu=𝒗^{\prime} 𝑨 𝒗$.

A matrix expression is $𝑨 𝑽=𝑩 𝑽 𝑴$ where $𝑴=\mathop{\mathrm{diag}}\nolimits\left\lbrace\mu _ {1}, \ldots, \mu _ {k}\right\rbrace$.

**Note (addendum).** Mathematical completion: Three well-posedness conditions for the matrix pencil $(𝑨, 𝑩)$ on $ℝ^{k \times k}$ (Horn and Johnson (2012, Section 7.6)): (1) When $𝑩$ is singular, $\mathop{\mathrm{det}}\nolimits(\mu 𝑩 - 𝑨)$ has degree $\lt k$ in $\mu$ and may have *no* finite roots (e.g., $k = 1, A = 1, B = 0$ gives $\mathop{\mathrm{det}}\nolimits(\mu\cdot 0 - 1) = -1 \ne 0$) or vanish identically for all $\mu \in ℂ$ when $\ker(𝑨) \cap \ker(𝑩) \ne \lbrace 𝟎\rbrace$; when $𝑩$ is nonsingular, $\mathop{\mathrm{det}}\nolimits(\mu 𝑩 - 𝑨) = \mathop{\mathrm{det}}\nolimits(𝑩)\mathop{\mathrm{det}}\nolimits(\mu 𝑰 _ {k} - 𝑩^{-1}𝑨)$ has exact degree $k$, and $\mu$ is a generalized eigenvalue iff $\ker(\mu 𝑩 - 𝑨) \ne \lbrace 𝟎\rbrace$ (requiring $𝒗 \ne 𝟎$). (2) Real normalization $𝒗^{\prime}𝑩𝒗 = 1$ requires $𝒗^{\prime}𝑩𝒗 \gt 0$, which is guaranteed for every $𝒗 \in ℝ^{k} \setminus \lbrace 𝟎\rbrace$ when $𝑩 \gt 0$ (`Definition (A.10 positive semi-definite and positive definite matrices)`), whereas indefinite $𝑩$ can give $𝒗^{\prime}𝑩𝒗 \le 0$. (3) Writing $𝑨𝑽 = 𝑩𝑽𝑴$ with nonsingular $k \times k$ $𝑽$ requires $k$ linearly independent generalized eigenvectors, which is guaranteed when $𝑨 = 𝑨^{\prime}$ and $𝑩 \gt 0$.

**Note.** Section A.14 Generalized Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 597-611; manuscript p. 967-968.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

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

---

### Theorem A.5

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.8 determinant), Definition (A.14 generalized eigenvalues and eigenvectors), Theorem A.1

**Regime.** Deterministic; invertible p x p matrix B, invertible r x r matrix C, and p x r matrix A.

**Delivers.** Equality of non-zero generalized eigenvalues of (A.8) and (A.9) and the eigenvector transformation w = mu^{-1/2} C^{-1} A' v in (A.10).

**Statement.**
**Theorem A.5** Suppose that $𝑩$ and $𝑪$ are invertible $p \times p$ and $r \times r$ matrices, respectively, and $𝑨$ is $p \times r$. Then the generalized eigenvalue problems

$$
    \mathop{\mathrm{det}}\nolimits\left(\mu 𝑩-𝑨 𝑪^{-1} 𝑨^{\prime}\right)=0 \qquad (\text{A.8})
$$

and

$$
    \mathop{\mathrm{det}}\nolimits\left(\mu 𝑪-𝑨^{\prime} 𝑩^{-1} 𝑨\right)=0 \qquad (\text{A.9})
$$

have the same non-zero generalized eigenvalues. Furthermore, for any such generalized eigenvalue $\mu$, if $𝒗$ and $𝒘$ are the associated generalized eigenvectors of (A.8) and (A.9), then

$$
    𝒘=\mu^{-1 / 2} 𝑪^{-1} 𝑨^{\prime} 𝒗 . \qquad (\text{A.10})
$$

**Proof.**
Let ${\mu \neq 0}$ be an eigenvalue of (A.8). Using Theorem A.1.8

$$
    \begin{aligned}
    0 & =\mathop{\mathrm{det}}\nolimits\left(\mu 𝑩-𝑨 𝑪^{-1} 𝑨^{\prime}\right) \cr
    & =\frac{\mathop{\mathrm{det}}\nolimits(\mu 𝑩)}{\mathop{\mathrm{det}}\nolimits(𝑪)} \mathop{\mathrm{det}}\nolimits\left(𝑪-𝑨^{\prime}(\mu 𝑩)^{-1} 𝑨\right) \cr
    & =\frac{\mathop{\mathrm{det}}\nolimits(𝑩)}{\mathop{\mathrm{det}}\nolimits(𝑪)} \mathop{\mathrm{det}}\nolimits\left(\mu 𝑪-𝑨^{\prime} 𝑩^{-1} 𝑨\right) .
    \end{aligned}
$$

Since $\mathop{\mathrm{det}}\nolimits(𝑩) / \mathop{\mathrm{det}}\nolimits(𝑪) \neq 0$ this implies (A.10) holds. Hence $\mu$ is an eigenvalue of (A.9), as claimed.
We next show that (A.10) is an eigenvector of (A.9). Note that the solutions to (A.8) and (A.9) satisfy

$$
    𝑩 𝒗 \mu=𝑨 𝑪^{-1} 𝑨^{\prime} 𝒗 \qquad (\text{A.11})
$$

and

$$
    𝑪 𝒘 \mu=𝑨^{\prime} 𝑩^{-1} 𝑨 𝒘 \qquad (\text{A.12})
$$

and are normalized so that $𝒗^{\prime} 𝑩 𝒗=1$ and $𝒘^{\prime} 𝑪 𝒘=1$. We show that (A.10) satisfies (A.12). Using (A.10), we find that the left-side of (A.12) equals

$$
    𝑪\left(\mu^{-1 / 2} 𝑪^{-1} 𝑨^{\prime}\right) \mu=𝑨^{\prime} \mu^{1 / 2}=𝑨^{\prime} 𝑩^{-1} 𝑩 𝒗 \mu^{1 / 2}=𝑨^{\prime} 𝑩^{-1} 𝑨 𝑪^{-1} 𝑨^{\prime} 𝒗 \mu^{-1 / 2}=𝑨^{\prime} 𝑩^{-1} 𝑨 𝒘 .
$$

The third equality is (A.11) and the final is (A.10). This shows that (A.12) holds and thus (A.10) is an eigenvector of (A.9) as stated.

**Note (printed slip).** In the proof, the third line of the determinant display omits the scalar factor $\mu^{p-r}$ when $p\neq r$ (since $\mathop{\mathrm{det}}\nolimits(\mu 𝑩)=\mu^{p}\mathop{\mathrm{det}}\nolimits(𝑩)$ whereas factoring $\mu^{-1}$ from the $r\times r$ matrix extracts $\mu^{-r}$), though ${\mu\neq 0}$ leaves the conclusion unaffected.

**Note (printed slip).** In the proof, the sentence following the determinant display prints 'this implies (A.10) holds'; read '(A.9) holds'.

**Note (printed slip).** In the proof, the final display prints $𝑪(\mu^{-1/2}𝑪^{-1}𝑨^{\prime})\mu = 𝑨^{\prime}\mu^{1/2}$ in its first two expressions, omitting the eigenvector $𝒗$; read $𝑪(\mu^{-1/2}𝑪^{-1}𝑨^{\prime}𝒗)\mu = 𝑨^{\prime}𝒗\mu^{1/2}$.

**Note (addendum).** Mathematical completion (audit of proof, non-vanishing of $𝒘$, and symmetry/positivity hypotheses for normalization): Compare Johansen (1995, Lemma A.9). (1) *Spectrum and multiplicities*: For arbitrary nonsingular $𝑩 \in ℝ^{p \times p}$, nonsingular $𝑪 \in ℝ^{r \times r}$, and $𝑨 \in ℝ^{p \times r}$, the corrected determinant identity (see printed-slip note) via items 2 and 8 of `Theorem A.1` for ${\mu \ne 0}$ is $\mathop{\mathrm{det}}\nolimits(\mu 𝑩 - 𝑨𝑪^{-1}𝑨^{\prime}) = \frac{\mathop{\mathrm{det}}\nolimits(\mu 𝑩)}{\mathop{\mathrm{det}}\nolimits(𝑪)}\mathop{\mathrm{det}}\nolimits(𝑪 - 𝑨^{\prime}(\mu 𝑩)^{-1}𝑨) = \mu^{p-r}\frac{\mathop{\mathrm{det}}\nolimits(𝑩)}{\mathop{\mathrm{det}}\nolimits(𝑪)}\mathop{\mathrm{det}}\nolimits(\mu 𝑪 - 𝑨^{\prime}𝑩^{-1}𝑨)$, proving that (A.8) and (A.9) share the exact same non-zero generalized eigenvalues $\mu \in ℂ \setminus \lbrace0\rbrace$ with identical algebraic multiplicities. (2) *Non-zero eigenvector check*: To conclude that $𝒘 := \mu^{-1/2}𝑪^{-1}𝑨^{\prime}𝒗$ in (A.10) is a genuine generalized eigenvector of (A.9), one must also verify $𝒘 \ne 𝟎$ (omitted in the printed proof): from (A.11), $𝑩𝒗\mu = 𝑨𝑪^{-1}𝑨^{\prime}𝒗 = \mu^{1/2}𝑨𝒘$; if $𝒘 = 𝟎$, then ${\mu \ne 0}$ and invertibility of $𝑩$ force $𝒗 = 𝟎$, contradicting $𝒗 \ne 𝟎$! (3) *Real* $\mu^{-1/2}$ *and normalization* $𝒘^{\prime}𝑪𝒘 = 1$: Under mere invertibility of $𝑩$ and $𝑪$, a non-zero root $\mu$ can be negative or complex so $\mu^{-1/2} \notin ℝ$ (e.g., $p = r = 1, A = 1, B = 1, C = -1$ gives $\mu = -1$), and $𝒘^{\prime}𝑪𝒘$ need not equal ${1}$ when $𝑪 \ne 𝑪^{\prime}$. Under Johansen's canonical-correlation hypotheses $𝑩 \gt 0$ and $𝑪 \gt 0$ (hence $𝑩 = 𝑩^{\prime}, 𝑪 = 𝑪^{\prime}$, $𝑪^{-1} \gt 0$, and $𝑨𝑪^{-1}𝑨^{\prime} \ge 0$ by `Theorem A.4`), every non-zero generalized eigenvalue satisfies $\mu = (𝒗^{\prime}𝑨𝑪^{-1}𝑨^{\prime}𝒗)/(𝒗^{\prime}𝑩𝒗) \gt 0$ so $\mu^{-1/2} \in (0, \infty)$ is real, and if $𝒗^{\prime}𝑩𝒗 = 1$, then symmetry $(𝑪^{-1})^{\prime} = 𝑪^{-1}$ and (A.11) yield $𝒘^{\prime}𝑪𝒘 = \mu^{-1}𝒗^{\prime}𝑨(𝑪^{-1})^{\prime}𝑪𝑪^{-1}𝑨^{\prime}𝒗 = \mu^{-1}𝒗^{\prime}𝑨𝑪^{-1}𝑨^{\prime}𝒗 = \mu^{-1}𝒗^{\prime}(𝑩𝒗\mu) = 𝒗^{\prime}𝑩𝒗 = 1$ (defining a bijection onto $𝑪$-normalized eigenvectors of (A.9) with inverse $𝒗 = \mu^{-1/2}𝑩^{-1}𝑨𝒘$).

**Note.** The sentence preceding the theorem attributes this dual generalized eigenvalue result to Lemma A.9 of Johansen (1995). Section A.14 Generalized Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 621-637; proof lines 639-668; manuscript p. 968.

**Note (references).** (1) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1160-L1390). Also: [`theorem_A_5_roundtrip`](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1392-L1416), [`theorem_A_5_eigvec_isUnit`](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1418-L1451)

---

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

---

### Result (A.15 determinant extrema of quadratic forms)

**Depends on:** Definition (A.8 determinant), Definition (A.10 positive semi-definite and positive definite matrices), Theorem A.3, Theorem A.4

**Regime.** Deterministic; k x k real symmetric positive definite matrix A > 0 with ordered eigenvalues lambda_1 >= ... >= lambda_k and orthonormal eigenvectors h_1, ..., h_k.

**Delivers.** Multivariate determinant-ratio extrema of det(X'AX)/det(X'X) and det(X'(I - A)X)/det(X'X) in terms of products of ordered eigenvalues.

**Statement.**
Suppose as well that $𝑨\gt0$ with ordered eigenvalues $\lambda _ {1} \geq \lambda _ {2} \geq \cdots \geq \lambda _ {k}$ and eigenvectors $\left[𝒉 _ {1}, \ldots, 𝒉 _ {k}\right]$.

- $\max _ {𝑿^{\prime} 𝑿=𝑰 _ {\ell}} \mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)=\max _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑿\right)}=\prod _ {i=1}^{\ell} \lambda _ {i}$. The solution is $𝑿=\left[𝒉 _ {1}, \ldots, 𝒉 _ {\ell}\right]$.
- $\min _ {𝑿^{\prime} 𝑿=𝑰 _ {\ell}} \mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)=\min _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑿\right)}=\prod _ {i=1}^{\ell} \lambda _ {k-i+1}$. The solution is $𝑿=\left[𝒉 _ {k-\ell+1}, \ldots, 𝒉 _ {k}\right]$.
- $\max _ {𝑿^{\prime} 𝑿=𝑰 _ {\ell}} \mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime}(𝑰-𝑨) 𝑿\right)=\max _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime}(𝑰-𝑨) 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑿\right)}=\prod _ {i=1}^{\ell}\left(1-\lambda _ {k-i+1}\right)$. The solution is $𝑿=\left[𝒉 _ {k-\ell+1}, \ldots, 𝒉 _ {k}\right]$.
- $\min _ {𝑿^{\prime} 𝑿=𝑰 _ {\ell}} \mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime}(𝑰-𝑨) 𝑿\right)=\min _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime}(𝑰-𝑨) 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑿\right)}=\prod _ {i=1}^{\ell}\left(1-\lambda _ {i}\right)$. The solution is $𝑿=\left[𝒉 _ {1}, \ldots, 𝒉 _ {\ell}\right]$.

**Proof.** Not proved in source. The book says: "For a proof see Theorem 11.15 of Magnus and Neudecker (2019)."

**Note (addendum).** The last two bullet items maximize and minimize $\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}(𝑰-𝑨)𝑿)$ under the stated hypothesis $𝑨\gt0$ alone. When ${\ell\geq 2}$, those product formulas also require $𝑰-𝑨\gt0$ (so every $1-\lambda _ i\gt0$, as in Magnus and Neudecker, 2019, Theorem 11.15), since two negative factors $1-\lambda _ i\lt0$ can otherwise multiply to a positive determinant exceeding the printed maximum.

**Note (addendum).** Mathematical completion (exact rank/PSD hypotheses and self-contained proof via Poincaré interlacing): Assume $1 \le \ell \le k$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = \ell$ in the unconstrained ratios (so $\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑿) \gt 0$), $𝑨 \ge 0$ in the first and second bullets (constrained and ratio forms alike; $𝑨 \gt 0$ is a special case), and in the third and fourth bullets assume instead (no sign condition on $𝑨$ is needed there) $𝑰 _ {k} - 𝑨 \ge 0$ ($\lambda _ {1} \le 1$) whenever ${\ell \ge 2}$ (see addendum; explicit counterexample breaking both formulas when $\lambda _ {1} \gt 1$: for $k = 3, \ell = 2$, and $𝑨 = \mathop{\mathrm{diag}}\nolimits(4, 3, 1/2) \gt 0$, $𝑿 = [𝒉 _ {1}, 𝒉 _ {2}]$ gives $\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}(𝑰 _ {3} - 𝑨)𝑿) = (-3)(-2) = 6 \gt -1 = (1 - \lambda _ {3})(1 - \lambda _ {2})$, while $𝑿 = [𝒉 _ {1}, 𝒉 _ {3}]$ gives $-3/2 \lt 6 = (1 - \lambda _ {1})(1 - \lambda _ {2})$; Magnus and Neudecker (2019, Theorem 11.15)). *Proof*: (1) For any $𝑿 \in ℝ^{k \times \ell}$ of rank $\ell$, setting $𝑮 := (𝑿^{\prime}𝑿)^{1/2} \gt 0$ and $\tilde{𝑿} := 𝑿𝑮^{-1}$ ($\tilde{𝑿}^{\prime}\tilde{𝑿} = 𝑰 _ {\ell}$) gives $\mathop{\mathrm{det}}\nolimits(\tilde{𝑿}^{\prime}𝑴\tilde{𝑿}) = \mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑴𝑿)/\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑿)$ by items 3 and 4 of `Theorem A.1`. (2) *Poincaré separation* (Magnus and Neudecker (2019, Theorem 11.10); Horn and Johnson (2012, Theorem 4.3.28)): Let $𝑿^{\prime}𝑿 = 𝑰 _ {\ell}$ and let $\nu _ {1} \ge \dots \ge \nu _ {\ell}$ be the ordered eigenvalues of $𝑿^{\prime}𝑨𝑿$ with orthonormal eigenvectors $𝒖 _ {1}, \dots, 𝒖 _ {\ell} \in ℝ^{\ell}$. Fix $j \in \lbrace1, \dots, \ell\rbrace$: since $𝑿$ is injective ($𝑿^{\prime}𝑿 = 𝑰 _ {\ell}$), $U _ {j} := \mathop{\mathrm{span}}\nolimits\lbrace{𝑿𝒖} _ {1}, \dots, 𝑿𝒖 _ {j}\rbrace \subseteq ℝ^{k}$ has dimension $j$ while $W _ {j} := \mathop{\mathrm{span}}\nolimits\lbrace 𝒉 _ {j}, \dots, 𝒉 _ {k}\rbrace$ has dimension $k - j + 1$; because $j + (k - j + 1) = k + 1 \gt k$, $U _ {j} \cap W _ {j}$ contains a unit vector $𝒙 = 𝑿𝒛$ ($\Vert 𝒛\Vert = 1, 𝒛 \in \mathop{\mathrm{span}}\nolimits\lbrace 𝒖 _ {1}, \dots, 𝒖 _ {j}\rbrace$), yielding $\nu _ {j} \le 𝒛^{\prime}(𝑿^{\prime}𝑨𝑿)𝒛 = 𝒙^{\prime}𝑨𝒙 \le \lambda _ {j}$, and applying this upper bound to $-𝑨$ at index $\ell - j + 1$ gives $\lambda _ {k-\ell+j} \le \nu _ {j} \le \lambda _ {j}$ for every $j = 1, \dots, \ell$. (3) Since $𝑨 \ge 0$ implies $0 \le \lambda _ {k-\ell+j} \le \nu _ {j} \le \lambda _ {j}$, multiplying these $\ell$ non-negative inequalities and invoking item 1 of `Theorem A.2` ($\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑨𝑿) = \prod _ {j=1}^{\ell} \nu _ {j}$) gives $\prod _ {j=1}^{\ell} \lambda _ {k-\ell+j} \le \mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑨𝑿) \le \prod _ {j=1}^{\ell} \lambda _ {j}$, attained at $[𝒉 _ {k-\ell+1}, \dots, 𝒉 _ {k}]$ and $[𝒉 _ {1}, \dots, 𝒉 _ {\ell}]$; when $𝑰 _ {k} - 𝑨 \ge 0$ (or $\ell = 1$), $𝑰 _ {k} - 𝑨$ has ordered eigenvalues $1 - \lambda _ {k} \ge \dots \ge 1 - \lambda _ {1} \ge 0$ (`Theorem A.2` item 6) with reversed eigenvectors $[𝒉 _ {k}, \dots, 𝒉 _ {1}]$, so the same argument yields bullets 3 and 4.

**Note.** Section A.15 Extrema of Quadratic Forms. Source passage: Appendix_A/Appendix_A.md, lines 690-695; manuscript p. 969.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L2629-L2818)

---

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

---

### Result (A.15 change-of-variables invariance of generalized determinant extrema)

**Depends on:** Definition (A.8 determinant), Definition (A.10 positive semi-definite and positive definite matrices), Theorem A.4, Result (A.15 generalized extrema of quadratic forms)

**Regime.** Deterministic; k x k real symmetric positive definite matrices A > 0, B > 0, and C > 0.

**Delivers.** Invariance of max_X and min_X of det(X'CACX)/det(X'CBCX) under congruent rescaling by C > 0.

**Statement.**
By change-of-variables we can re-express one eigenvalue problem in terms of another. For example, let $𝑨\gt0, 𝑩\gt0$, and $𝑪\gt0$. Then

$$
    \max _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑪 𝑨 𝑪 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑪 𝑩 𝑪 𝑿\right)}=\max _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑩 𝑿\right)}
$$

and

$$
    \min _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑪 𝑨 𝑪 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑪 𝑩 𝑪 𝑿\right)}=\min _ {𝑿} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑨 𝑿\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑿^{\prime} 𝑩 𝑿\right)} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (exact rank/invertibility hypotheses and omitted proof): Assume $1 \le \ell \le k$, symmetric $𝑨 \gt 0$ (or $𝑨 \ge 0$) and $𝑩 \gt 0$ in $ℝ^{k \times k}$, symmetric $𝑪 \gt 0$ in $ℝ^{k \times k}$, and optimize over $𝑿 \in ℝ^{k \times \ell}$ of full column rank $\ell$ (so $\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑩𝑿) \gt 0$ and $\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑪𝑩𝑪𝑿) \gt 0$; nonsingularity of $𝑪$ is essential, as $𝑪 = 𝟎$ leaves ${0}/0$ undefined). *Proof*: Since $𝑪 \gt 0$, $𝑪 = 𝑪^{\prime}$ is symmetric and nonsingular (`Theorem A.4` item 2), so $𝑿^{\prime}𝑪𝑨𝑪𝑿 = (𝑪𝑿)^{\prime}𝑨(𝑪𝑿)$ and $𝑿^{\prime}𝑪𝑩𝑪𝑿 = (𝑪𝑿)^{\prime}𝑩(𝑪𝑿)$. Because $𝑿 \mapsto 𝒀 := 𝑪𝑿$ is a bijection of $\lbrace 𝑿 \in ℝ^{k \times \ell} : \mathop{\mathrm{rank}}\nolimits(𝑿) = \ell\rbrace$ onto itself with inverse $𝒀 \mapsto 𝑪^{-1}𝒀$, the image sets of objective values $\lbrace\frac{\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑪𝑨𝑪𝑿)}{\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑪𝑩𝑪𝑿)} : \mathop{\mathrm{rank}}\nolimits(𝑿) = \ell\rbrace$ and $\lbrace\frac{\mathop{\mathrm{det}}\nolimits(𝒀^{\prime}𝑨𝒀)}{\mathop{\mathrm{det}}\nolimits(𝒀^{\prime}𝑩𝒀)} : \mathop{\mathrm{rank}}\nolimits(𝒀) = \ell\rbrace$ are identical, forcing equality of both their maxima ($\prod _ {i=1}^{\ell} \mu _ {i}$) and their minima ($\prod _ {i=1}^{\ell} \mu _ {k-i+1}$), with optimizers related by $𝑿 _ {\ast} = 𝑪^{-1}𝒀 _ {\ast}$ (more generally, for any nonsingular not-necessarily-symmetric $𝑪$, the same bijection proves invariance of $\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑪^{\prime}𝑨𝑪𝑿)/\mathop{\mathrm{det}}\nolimits(𝑿^{\prime}𝑪^{\prime}𝑩𝑪𝑿){}$).

**Note.** Section A.15 Extrema of Quadratic Forms. Source passage: Appendix_A/Appendix_A.md, lines 722-732; manuscript p. 970.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3121-L3169)

---

[Previous part](part_03.md) · [Next part](part_05.md)
