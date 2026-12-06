[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.1

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.1 identity matrix), Definition (A.1 partitioned matrix), Definition (A.4 matrix multiplication), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Definition (A.8 determinant), Definition (A.8 minor cofactor and Laplace expansion)

**Regime.** Deterministic; square matrices (k x k unless dimensions are stated explicitly, nonsingular where inverted).

**Delivers.** Twelve algebraic identities and characterizations for determinants, block determinants, nonsingularity, and cofactor matrix inversion.

**Statement.**
**Theorem A.1** Properties of the determinant

1. $\mathop{\mathrm{det}}\nolimits(𝑨)=\mathop{\mathrm{det}}\nolimits\left(𝑨^{\prime}\right)$
2. $\mathop{\mathrm{det}}\nolimits(c 𝑨)=c^{k} \mathop{\mathrm{det}}\nolimits 𝑨$
3. $\mathop{\mathrm{det}}\nolimits(𝑨𝑩)=\mathop{\mathrm{det}}\nolimits(𝑩 𝑨)=(\mathop{\mathrm{det}}\nolimits 𝑨)(\mathop{\mathrm{det}}\nolimits 𝑩)$
4. $\mathop{\mathrm{det}}\nolimits\left(𝑨^{-1}\right)=(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}$
5.

$$
    \mathop{\mathrm{det}}\nolimits\left[\begin{array}{ll}𝑨 & 𝑩 \cr 𝑪 & 𝑫\end{array}\right]=(\mathop{\mathrm{det}}\nolimits 𝑫) \mathop{\mathrm{det}}\nolimits\left(𝑨-𝑩 𝑫^{-1} 𝑪\right)
$$

if $\mathop{\mathrm{det}}\nolimits 𝑫 \neq 0$

6.

$$
    \mathop{\mathrm{det}}\nolimits\left[\begin{array}{ll}𝑨 & 𝑩 \cr 𝟎 & 𝑫\end{array}\right]=\mathop{\mathrm{det}}\nolimits(𝑨)(\mathop{\mathrm{det}}\nolimits 𝑫)
$$

and

$$
    \mathop{\mathrm{det}}\nolimits\left[\begin{array}{ll}𝑨 & 𝟎 \cr 𝑪 & 𝑫\end{array}\right]=\mathop{\mathrm{det}}\nolimits(𝑨)(\mathop{\mathrm{det}}\nolimits 𝑫)
$$

7. If $𝑨$ is $p \times q$ and $𝑩$ is $q \times p$ then $\mathop{\mathrm{det}}\nolimits\left(𝑰 _ {p}+𝑨 𝑩\right)=\mathop{\mathrm{det}}\nolimits\left(𝑰 _ {q}+𝑩 𝑨\right)$
8. If $𝑨$ and $𝑫$ are invertible then $\mathop{\mathrm{det}}\nolimits\left(𝑨-𝑩 𝑫^{-1} 𝑪\right)=\frac{\mathop{\mathrm{det}}\nolimits(𝑨)}{\mathop{\mathrm{det}}\nolimits(𝑫)} \mathop{\mathrm{det}}\nolimits\left(𝑫-𝑪𝑨^{-1} 𝑩\right)$
9. $\mathop{\mathrm{det}}\nolimits 𝑨 \neq 0$ if and only if $𝑨$ is nonsingular
10. If $𝑨$ is triangular (upper or lower), then $\mathop{\mathrm{det}}\nolimits 𝑨=\prod _ {i=1}^{k} a _ {i i}$
11. If $𝑨$ is orthonormal, then $\mathop{\mathrm{det}}\nolimits 𝑨= \pm 1$
12. $𝑨^{-1}=(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1} 𝑪$ where $𝑪=\left(C _ {i j}\right)$ is the matrix of cofactors

**Proof.** Not proved in source.

**Note (addendum).** Part 12 prints $𝑨^{-1}=(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪$ where $𝑪=(C _ {i j})$ is the matrix of cofactors, omitting the transpose on $𝑪$. Because $\sum _ {j=1}^{k} a _ {ij} C _ {kj} = (\mathop{\mathrm{det}}\nolimits 𝑨)\thinspace\mathbb{1}\lbrace i=k\rbrace$, the inverse equals $(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪^{\prime}$ rather than $(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪$ whenever $𝑨$ is non-symmetric.

**Note (addendum).** Mathematical completion (exact conformability hypotheses and omitted proofs of all 12 determinant properties): Unless otherwise stated, $𝑨, 𝑩 \in ℝ^{k \times k}$ ($k \ge 1$); in item 3 both $𝑨$ and $𝑩$ must be square $k \times k$ (for $𝑨 = (1, 0)$ and $𝑩 = (1, 0)^{\prime}$, $\mathop{\mathrm{det}}\nolimits(𝑨𝑩) = 1 \ne 0 = \mathop{\mathrm{det}}\nolimits(𝑩𝑨)$ and $\mathop{\mathrm{det}}\nolimits 𝑨$ is undefined); in items 4 and 12 $𝑨$ must be nonsingular; in items 5, 6, and 8 the diagonal blocks $𝑨 \in ℝ^{p \times p}$ and $𝑫 \in ℝ^{q \times q}$ must be square (Horn and Johnson (2012, Section 0.3) and Horn and Johnson (2012, Section 0.8.5)). *Proofs*: (1) Reindexing $\prod _ {m=1}^{k} a _ {\pi(m),m} = \prod _ {r=1}^{k} a _ {r,\pi^{-1}(r)}$ via $r = \pi(m)$ and using the bijection $\pi \mapsto \pi^{-1}$ on $S _ {k}$ with $\varepsilon _ {\pi^{-1}} = \varepsilon _ {\pi}$ gives $\mathop{\mathrm{det}}\nolimits(𝑨^{\prime}) = \mathop{\mathrm{det}}\nolimits(𝑨)$. (2) Factoring $c$ from each of the $k$ entries in $\prod _ {m=1}^{k} (ca _ {m,\pi(m)}) = c^{k}\prod _ {m=1}^{k} a _ {m,\pi(m)}$ gives $\mathop{\mathrm{det}}\nolimits(c𝑨) = c^{k}\mathop{\mathrm{det}}\nolimits 𝑨$. (10) If $𝑨$ is upper (resp. lower) triangular, $\prod _ {m=1}^{k} a _ {m,\pi(m)} = 0$ whenever $\pi(m) \lt m$ (resp. $\pi(m) \gt m$) for some $m$; since $\sum _ {m=1}^{k}(\pi(m) - m) = 0$, $\pi(m) \ge m$ (resp. $\le m$) for all $m$ forces $\pi = \mathrm{id}$, leaving $\varepsilon _ {\mathrm{id}}\prod _ {i=1}^{k} a _ {ii} = \prod _ {i=1}^{k} a _ {ii}$ (in particular $\mathop{\mathrm{det}}\nolimits 𝑰 _ {k} = 1$). (3) Expanding $(𝑨𝑩) _ {mr} = \sum _ {\ell _ {m}=1}^{k} a _ {m,\ell _ {m}}b _ {\ell _ {m},r}$ in `Definition (A.8 determinant)` gives $\mathop{\mathrm{det}}\nolimits(𝑨𝑩) = \sum _ {\ell _ {1},\dots,\ell _ {k}=1}^{k} a _ {1,\ell _ {1}}\cdots a _ {k,\ell _ {k}}(\sum _ {\pi \in S _ {k}} \varepsilon _ {\pi} b _ {\ell _ {1},\pi(1)}\cdots b _ {\ell _ {k},\pi(k)})$; the inner sum vanishes whenever $(\ell _ {1}, \dots, \ell _ {k})$ repeats an index (transposition pairing) and equals $\varepsilon _ {\sigma}\mathop{\mathrm{det}}\nolimits 𝑩$ when $\sigma = (\ell _ {1}, \dots, \ell _ {k}) \in S _ {k}$ (substituting $\pi = \tau \circ \sigma$, $\varepsilon _ {\pi} = \varepsilon _ {\tau}\varepsilon _ {\sigma}$), yielding $\mathop{\mathrm{det}}\nolimits(𝑨𝑩) = (\mathop{\mathrm{det}}\nolimits 𝑨)(\mathop{\mathrm{det}}\nolimits 𝑩) = \mathop{\mathrm{det}}\nolimits(𝑩𝑨)$. (4) Applying (3) and (10) to $𝑨𝑨^{-1} = 𝑰 _ {k}$ gives $(\mathop{\mathrm{det}}\nolimits 𝑨)(\mathop{\mathrm{det}}\nolimits 𝑨^{-1}) = 1$, so $\mathop{\mathrm{det}}\nolimits 𝑨 \ne 0$ and $\mathop{\mathrm{det}}\nolimits(𝑨^{-1}) = (\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}$. (9 & 12) From `Definition (A.8 minor cofactor and Laplace expansion)`, $\sum _ {j=1}^{k} a _ {ij}C _ {\ell j} = (\mathop{\mathrm{det}}\nolimits 𝑨)\mathbb{1}\lbrace i = \ell\rbrace$ means $𝑨𝑪^{\prime} = (\mathop{\mathrm{det}}\nolimits 𝑨)𝑰 _ {k}$ (and $𝑪^{\prime}𝑨 = (\mathop{\mathrm{det}}\nolimits 𝑨)𝑰 _ {k}$ via $𝑨^{\prime}$), where $𝑪^{\prime} = \mathop{\mathrm{adj}}\nolimits(𝑨)$ is the *transposed* cofactor matrix (see addendum on item 12); thus $\mathop{\mathrm{det}}\nolimits 𝑨 \ne 0$ implies $𝑨$ is nonsingular with corrected inverse $𝑨^{-1} = (\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪^{\prime}$, while nonsingularity of $𝑨$ implies $\mathop{\mathrm{det}}\nolimits 𝑨 \ne 0$ by (4), proving (9). (6) For $𝑴 = \bigl[\substack{𝑨\cr 𝟎}\mkern4mu \substack{𝑩\cr 𝑫}\bigr]$, any $\pi \in S _ {p+q}$ with non-zero product must map $\lbrace p+1, \dots, p+q\rbrace$ into itself, decomposing $\pi = (\sigma, \tau) \in S _ {p} \times S _ {q}$ with $\varepsilon _ {\pi} = \varepsilon _ {\sigma}\varepsilon _ {\tau}$ and factoring $\mathop{\mathrm{det}}\nolimits 𝑴 = (\mathop{\mathrm{det}}\nolimits 𝑨)(\mathop{\mathrm{det}}\nolimits 𝑫)$ (and (1) gives the lower-block-triangular case). (5 & 8) When $\mathop{\mathrm{det}}\nolimits 𝑫 \ne 0$, $𝑫^{-1}$ exists by (9), and applying (3), (6), and (10) to $\bigl[\substack{𝑨\cr 𝑪}\mkern4mu \substack{𝑩\cr 𝑫}\bigr] = \bigl[\substack{𝑰 _ {p}\cr 𝟎}\mkern4mu \substack{𝑩𝑫^{-1}\cr 𝑰 _ {q}}\bigr]\bigl[\substack{𝑨 - 𝑩𝑫^{-1}𝑪\cr 𝟎}\mkern4mu \substack{𝟎\cr 𝑫}\bigr]\bigl[\substack{𝑰 _ {p}\cr 𝑫^{-1}𝑪}\mkern4mu \substack{𝟎\cr 𝑰 _ {q}}\bigr]$ yields (5); equating (5) with the symmetric LDU reduction $(\mathop{\mathrm{det}}\nolimits 𝑨)\mathop{\mathrm{det}}\nolimits(𝑫 - 𝑪𝑨^{-1}𝑩)$ when $𝑨$ is also invertible gives (8). (7) Applying (5) and its $(1, 1)$-block counterpart to $\bigl[\substack{𝑰 _ {p}\cr 𝑩}\mkern4mu \substack{-𝑨\cr 𝑰 _ {q}}\bigr]$ equates $\mathop{\mathrm{det}}\nolimits(𝑰 _ {p} + 𝑨𝑩) = \mathop{\mathrm{det}}\nolimits(𝑰 _ {q} + 𝑩𝑨)$ (Sylvester's determinant identity). (11) For $k \times k$ orthonormal $𝑨$ ($𝑨^{\prime}𝑨 = 𝑰 _ {k}$), (1), (3), and (10) give $(\mathop{\mathrm{det}}\nolimits 𝑨)^{2} = \mathop{\mathrm{det}}\nolimits(𝑨^{\prime}𝑨) = 1$, so $\mathop{\mathrm{det}}\nolimits 𝑨 = \pm 1$.

**Note.** Section A.8 Determinant. Source passage: Appendix_A/Appendix_A.md, lines 410-423; manuscript p. 963-964.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L616-L708)
