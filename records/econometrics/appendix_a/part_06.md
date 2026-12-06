[Econometrics: records](../README.md) / [`appendix_a`](../appendix_a.md) / part 6 of 6

### Definition (A.21 vec operator)

**Depends on:** Definition (A.1 scalars vectors and matrices)

**Statement.**
Let $𝑨=\left[𝒂 _ {1} \quad 𝒂 _ {2} \quad \cdots \quad 𝒂 _ {n}\right]$ be $m \times n$. The **vec** of $𝑨$, denoted by $\mathop{\mathrm{vec}}\nolimits(𝑨)$, is the $m n \times 1$ vector

$$
    \mathop{\mathrm{vec}}\nolimits(𝑨)=\left(\begin{array}{c}
    𝒂 _ {1} \cr
    𝒂 _ {2} \cr
    \vdots \cr
    𝒂 _ {n}
    \end{array}\right) .
$$

**Note (addendum).** Mathematical completion: For fixed dimensions $(m, n)$, $\mathop{\mathrm{vec}}\nolimits : ℝ^{m \times n} \to ℝ^{mn}$ is a linear vector-space isomorphism (`Matrix.vec` in `Mathlib`) with explicit coordinate index $(\mathop{\mathrm{vec}}\nolimits 𝑨) _ {(j-1)m+i} = a _ {ij}$ ($1 \le i \le m, 1 \le j \le n$) and Euclidean inner-product identity $(\mathop{\mathrm{vec}}\nolimits 𝑨)^{\prime}\mathop{\mathrm{vec}}\nolimits 𝑩 = \sum _ {j=1}^{n}\sum _ {i=1}^{m} a _ {ij}b _ {ij} = \mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑩)$ for $𝑨, 𝑩 \in ℝ^{m \times n}$ (Magnus and Neudecker (2019, Section 2.4)). Note that $\mathop{\mathrm{vec}}\nolimits(𝑨) = \mathop{\mathrm{vec}}\nolimits(𝑩)$ implies $𝑨 = 𝑩$ only when $𝑨$ and $𝑩$ have the same dimensions (for instance, $\mathop{\mathrm{vec}}\nolimits(𝒂^{\prime}) = \mathop{\mathrm{vec}}\nolimits(𝒂) = 𝒂$ for any column vector $𝒂 \in ℝ^{m}$, although $𝒂^{\prime}$ is $1 \times m$ and $𝒂$ is $m \times 1$).

**Note.** Section A.21 Kronecker Products and the Vec Operator. Source passage: Appendix_A/Appendix_A.md, lines 1024-1033; manuscript p. 976.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Definition (A.21 Kronecker product)

**Depends on:** Definition (A.1 partitioned matrix), Definition (A.4 scalar product vector inner product and orthogonality)

**Statement.**
Let $𝑨=\left(a _ {i j}\right)$ be an $m \times n$ matrix and let $𝑩$ be any matrix. The **Kronecker product** of $𝑨$ and $𝑩$, denoted $𝑨 \otimes 𝑩$, is the matrix

$$
    𝑨 \otimes 𝑩=\left[\begin{array}{cccc}
    a _ {11} 𝑩 & a _ {12} 𝑩 & \cdots & a _ {1 n} 𝑩 \cr
    a _ {21} 𝑩 & a _ {22} 𝑩 & \cdots & a _ {2 n} 𝑩 \cr
    \vdots & \vdots & & \vdots \cr
    a _ {m 1} 𝑩 & a _ {m 2} 𝑩 & \cdots & a _ {m n} 𝑩
    \end{array}\right] .
$$

**Note (addendum).** Mathematical completion: Unlike ordinary matrix multiplication, $𝑨 \otimes 𝑩$ (`Matrix.kroneckerMap (*)` in `Mathlib`; Magnus and Neudecker (2019, Section 2.2) and Horn and Johnson (1991, Definition 4.2.1)) is defined for **all** matrix dimensions $𝑨 = (a _ {ij}) \in ℝ^{m \times n}$ and $𝑩 = (b _ {rs}) \in ℝ^{p \times q}$ without conformability restrictions, producing an $(mp) \times (nq)$ matrix with scalar entry $(𝑨 \otimes 𝑩) _ {(i-1)p+r,\thinspace(j-1)q+s} = a _ {ij}b _ {rs}$ ($1 \le i \le m, 1 \le j \le n, 1 \le r \le p, 1 \le s \le q$). It is bilinear in both arguments (so $𝑨 \otimes (𝑩 + 𝑪) = 𝑨 \otimes 𝑩 + 𝑨 \otimes 𝑪$ and $(c𝑨) \otimes 𝑩 = 𝑨 \otimes (c𝑩) = c(𝑨 \otimes 𝑩){}$) and non-commutative in general ($𝑨 \otimes 𝑩 \ne 𝑩 \otimes 𝑨$, though they are permutation-equivalent via commutation matrices; Horn and Johnson (1991, Corollary 4.3.10)).

**Note.** Section A.21 Kronecker Products and the Vec Operator. Source passage: Appendix_A/Appendix_A.md, lines 1035-1044; manuscript p. 976.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (1991). Topics in Matrix Analysis. Cambridge University Press. · [DOI 10.1017/CBO9780511840371](https://doi.org/10.1017/CBO9780511840371) · ISBN 0-521-30587-X (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Theorem A.7

**Depends on:** Definition (A.3 matrix addition), Definition (A.4 matrix multiplication), Definition (A.5 trace), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.8 determinant), Definition (A.10 positive semi-definite and positive definite matrices), Definition (A.21 vec operator), Definition (A.21 Kronecker product)

**Regime.** Deterministic; conformable matrices (square in part 5 and part 6, nonsingular in part 7, positive definite in part 8).

**Delivers.** Ten algebraic identities for Kronecker products and the vec operator, including mixed-product, transpose, trace, determinant, inverse, positive definiteness, and vec(ABC) formulas.

**Statement.**
**Theorem A.7** Properties of the Kronecker product

1. $(𝑨+𝑩) \otimes 𝑪=𝑨 \otimes 𝑪+𝑩 \otimes 𝑪$
2. $(𝑨 \otimes 𝑩)(𝑪 \otimes 𝑫)=𝑨 𝑪 \otimes 𝑩 𝑫$
3. $𝑨 \otimes(𝑩 \otimes 𝑪)=(𝑨 \otimes 𝑩) \otimes C$
4. $(𝑨 \otimes 𝑩)^{\prime}=𝑨^{\prime} \otimes 𝑩^{\prime}$
5. $\mathop{\mathrm{tr}}\nolimits(𝑨 \otimes 𝑩)=\mathop{\mathrm{tr}}\nolimits(𝑨) \mathop{\mathrm{tr}}\nolimits(𝑩)$
6. If $𝑨$ is $m \times m$ and $𝑩$ is $n \times n, \mathop{\mathrm{det}}\nolimits(𝑨 \otimes 𝑩)=(\mathop{\mathrm{det}}\nolimits(𝑨))^{n}(\mathop{\mathrm{det}}\nolimits(𝑩))^{m}$
7. $(𝑨 \otimes 𝑩)^{-1}=𝑨^{-1} \otimes 𝑩^{-1}$
8. If $𝑨\gt0$ and $𝑩\gt0$ then $𝑨 \otimes 𝑩\gt0$
9. $\mathop{\mathrm{vec}}\nolimits(𝑨𝑩𝑪)=\left(𝑪^{\prime} \otimes 𝑨\right) \mathop{\mathrm{vec}}\nolimits(𝑩)$
10. $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩𝑪𝑫)=\mathop{\mathrm{vec}}\nolimits\left(𝑫^{\prime}\right)^{\prime}\left(𝑪^{\prime} \otimes 𝑨\right) \mathop{\mathrm{vec}}\nolimits(𝑩)$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (exact dimension/invertibility hypotheses and omitted proofs of all 10 Kronecker/`vec` properties): Exact dimensions (Magnus and Neudecker (2019, Section 2.2), Magnus and Neudecker (2019, Section 2.3), Magnus and Neudecker (2019, Theorem 2.2), Magnus and Neudecker (2019, Theorem 2.3), and Horn and Johnson (1991, Section 4.2)): (1) $𝑨, 𝑩 \in ℝ^{m \times n}$, $𝑪 \in ℝ^{p \times q}$: block $(i, j)$ is $(a _ {i j} + b _ {i j})𝑪 = a _ {i j}𝑪 + b _ {i j}𝑪$. (2) Conformable $𝑨 \in ℝ^{m \times n}, 𝑪 \in ℝ^{n \times r}, 𝑩 \in ℝ^{p \times q}, 𝑫 \in ℝ^{q \times s}$: by `Definition (A.4 partitioned matrix multiplication)`, the $(i, \ell)$ $p \times s$ block of $(𝑨 \otimes 𝑩)(𝑪 \otimes 𝑫)$ is $\sum _ {j=1}^{n}(a _ {ij}𝑩)(c _ {j\ell}𝑫) = (\sum _ {j=1}^{n} a _ {ij}c _ {j\ell})𝑩𝑫 = (𝑨𝑪) _ {i\ell}𝑩𝑫$, matching $𝑨𝑪 \otimes {𝑩𝑫}$. (3) Arbitrary $𝑨 \in ℝ^{m \times n}, 𝑩 \in ℝ^{p \times q}, 𝑪 \in ℝ^{r \times s}$: both $(mpr) \times (nqs)$ matrices have entry $a _ {ij}b _ {uv}c _ {\alpha\beta}$ at composite row $(i, u, \alpha)$ and column $(j, v, \beta)$. (4) Arbitrary $𝑨 \in ℝ^{m \times n}, 𝑩 \in ℝ^{p \times q}$: block $(j, i)$ of $(𝑨 \otimes 𝑩)^{\prime}$ is $(a _ {ij}𝑩)^{\prime} = a _ {ij}𝑩^{\prime}$, matching $𝑨^{\prime} \otimes 𝑩^{\prime}$. (5) Square $𝑨 \in ℝ^{m \times m}, 𝑩 \in ℝ^{n \times n}$: $\mathop{\mathrm{tr}}\nolimits(𝑨 \otimes 𝑩) = \sum _ {i=1}^{m}\mathop{\mathrm{tr}}\nolimits(a _ {ii}𝑩) = (\sum _ {i=1}^{m} a _ {ii})\mathop{\mathrm{tr}}\nolimits(𝑩) = \mathop{\mathrm{tr}}\nolimits(𝑨)\mathop{\mathrm{tr}}\nolimits(𝑩)$. (6) Square $𝑨 \in ℝ^{m \times m}, 𝑩 \in ℝ^{n \times n}$ (`Matrix.det_kronecker` in `Mathlib`; Magnus and Neudecker (2019, Corollary 2.2)): by (2), $𝑨 \otimes 𝑩 = (𝑨 \otimes 𝑰 _ {n})(𝑰 _ {m} \otimes 𝑩)$. Here $𝑰 _ {m} \otimes 𝑩 = \mathop{\mathrm{diag}}\nolimits(𝑩, \dots, 𝑩)$ ($m$ diagonal blocks) has determinant $(\mathop{\mathrm{det}}\nolimits 𝑩)^{m}$ by repeated item 6 of `Theorem A.1`, while letting $𝑲 _ {m,n} \in ℝ^{mn \times mn}$ be the commutation permutation matrix swapping composite indices $(i, r) \mapsto (r, i)$ ($𝑲 _ {m,n}^{\prime}𝑲 _ {m,n} = 𝑰 _ {mn}$) gives $𝑲 _ {m,n}^{\prime}(𝑨 \otimes 𝑰 _ {n})𝑲 _ {m,n} = 𝑰 _ {n} \otimes 𝑨 = \mathop{\mathrm{diag}}\nolimits(𝑨, \dots, 𝑨)$ ($n$ blocks), so items 3, 4, and 6 of `Theorem A.1` yield $\mathop{\mathrm{det}}\nolimits(𝑨 \otimes 𝑰 _ {n}) = (\mathop{\mathrm{det}}\nolimits 𝑨)^{n}$ and $\mathop{\mathrm{det}}\nolimits(𝑨 \otimes 𝑩) = (\mathop{\mathrm{det}}\nolimits 𝑨)^{n}(\mathop{\mathrm{det}}\nolimits 𝑩)^{m}$. (7) Nonsingular $𝑨 \in ℝ^{m \times m}, 𝑩 \in ℝ^{n \times n}$: by (2), $(𝑨 \otimes 𝑩)(𝑨^{-1} \otimes 𝑩^{-1}) = 𝑰 _ {m} \otimes 𝑰 _ {n} = 𝑰 _ {mn} = (𝑨^{-1} \otimes 𝑩^{-1})(𝑨 \otimes 𝑩)$ (and by (6), $𝑨 \otimes 𝑩$ is nonsingular iff both $𝑨$ and $𝑩$ are nonsingular). (8) Symmetric $𝑨 \gt 0$ ($ℝ^{m \times m}$) and $𝑩 \gt 0$ ($ℝ^{n \times n}$): `Theorem A.3` and `Theorem A.4` give $𝑨 = 𝑯 _ {A}\boldsymbol{\Lambda} _ {A}𝑯 _ {A}^{\prime}$ ($\lambda _ {i} \gt 0$) and $𝑩 = 𝑯 _ {B}\boldsymbol{\Lambda} _ {B}𝑯 _ {B}^{\prime}$ ($\mu _ {j} \gt 0$); by (2) and (4), $𝑨 \otimes 𝑩$ is symmetric and equals $(𝑯 _ {A} \otimes 𝑯 _ {B})(\boldsymbol{\Lambda} _ {A} \otimes \boldsymbol{\Lambda} _ {B})(𝑯 _ {A} \otimes 𝑯 _ {B})^{\prime}$ with orthogonal $𝑯 _ {A} \otimes 𝑯 _ {B}$ and diagonal entries $\lambda _ {i}\mu _ {j} \gt 0$, so $𝑨 \otimes 𝑩 \gt 0$ by `Theorem A.4` item 4 (similarly $𝑨 \ge 0, 𝑩 \ge 0 \implies 𝑨 \otimes 𝑩 \ge 0$, and $\mathop{\mathrm{rank}}\nolimits(𝑨 \otimes 𝑩) = \mathop{\mathrm{rank}}\nolimits(𝑨)\mathop{\mathrm{rank}}\nolimits(𝑩)$; Magnus and Neudecker (2019, Corollary 2.3)). (9) Conformable $𝑨 \in ℝ^{m \times n}, 𝑩 \in ℝ^{n \times p}, 𝑪 \in ℝ^{p \times q}$ (Roth (1934)): for any $𝒖 \in ℝ^{m}, 𝒗 \in ℝ^{q}$, column $\ell$ of $𝒖𝒗^{\prime}$ is $v _ {\ell}𝒖$, so $\mathop{\mathrm{vec}}\nolimits(𝒖𝒗^{\prime}) = 𝒗 \otimes 𝒖$; decomposing $𝑩 = \sum _ {j=1}^{p} 𝒃 _ {j}𝒆 _ {j}^{\prime}$ ($𝒃 _ {j}$ column $j$ of $𝑩$) and using (2) gives $\mathop{\mathrm{vec}}\nolimits(𝑨𝑩𝑪)$ ${} = \sum _ {j=1}^{p}\mathop{\mathrm{vec}}\nolimits((𝑨𝒃 _ {j})(𝑪^{\prime}𝒆 _ {j})^{\prime})$ ${} = \sum _ {j=1}^{p}((𝑪^{\prime}𝒆 _ {j}) \otimes (𝑨𝒃 _ {j}))$ ${} = (𝑪^{\prime} \otimes 𝑨)\sum _ {j=1}^{p}(𝒆 _ {j} \otimes 𝒃 _ {j})$ ${} = (𝑪^{\prime} \otimes 𝑨)\sum _ {j=1}^{p}\mathop{\mathrm{vec}}\nolimits(𝒃 _ {j}𝒆 _ {j}^{\prime})$ ${} = (𝑪^{\prime} \otimes 𝑨)\mathop{\mathrm{vec}}\nolimits(𝑩)$. (10) Conformable $𝑨 \in ℝ^{m \times n}, 𝑩 \in ℝ^{n \times p}, 𝑪 \in ℝ^{p \times q}, 𝑫 \in ℝ^{q \times m}$ (so $𝑨𝑩𝑪𝑫 \in ℝ^{m \times m}$ is square): using `Result (A.5 trace of a matrix product)`, $(\mathop{\mathrm{vec}}\nolimits 𝑿)^{\prime}\mathop{\mathrm{vec}}\nolimits 𝒀 = \mathop{\mathrm{tr}}\nolimits(𝑿^{\prime}𝒀)$ (`Definition (A.21 vec operator)`), and (9), $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩𝑪𝑫) = \mathop{\mathrm{tr}}\nolimits(𝑫(𝑨𝑩𝑪)) = \mathop{\mathrm{vec}}\nolimits(𝑫^{\prime})^{\prime}\mathop{\mathrm{vec}}\nolimits(𝑨𝑩𝑪) = \mathop{\mathrm{vec}}\nolimits(𝑫^{\prime})^{\prime}(𝑪^{\prime} \otimes 𝑨)\mathop{\mathrm{vec}}\nolimits(𝑩)$.

**Note.** The preceding sentence states the standing hypothesis that all matrix multiplications in the listed identities are conformable. Section A.21 Kronecker Products and the Vec Operator. Source passage: Appendix_A/Appendix_A.md, lines 1048-1059; manuscript p. 976.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (1991). Topics in Matrix Analysis. Cambridge University Press. · [DOI 10.1017/CBO9780511840371](https://doi.org/10.1017/CBO9780511840371) · ISBN 0-521-30587-X (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Roth, William E. (1934): “On direct product matrices,” *Bulletin of the American Mathematical Society*, 40, 461-468. · [DOI 10.1090/s0002-9904-1934-05899-3](https://doi.org/10.1090/s0002-9904-1934-05899-3)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3180-L3219). Also: [`theorem_A_7_isUnit_iff_posSemidef`](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3221-L3233)

---

### Definition (A.22 vector norm and seminorm)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.2 complex vectors matrices and conjugate transpose), Definition (A.3 matrix addition), Definition (A.4 scalar product vector inner product and orthogonality)

**Statement.**
Given a vector space $V$ (such as Euclidean space $ℝ^{m}$ ) a **norm** is a function $\rho: V \rightarrow ℝ$ with the properties

1. $\rho(c 𝒂)=\vert c\vert \rho(𝒂)$ for any complex number $c$ and $𝒂 \in V$
2. $\rho(𝒂+𝒃) \leq \rho(𝒂)+\rho(𝒃)$
3. If $\rho(𝒂)=0$ then $𝒂=0$.

A seminorm on $V$ is a function which satisfies the first two properties. The second property is known as the triangle inequality. It is the one property which typically needs a careful demonstration (as the other two properties typically hold by inspection).

**Note (addendum).** Mathematical completion: Two structural remarks (`Seminorm` and `NormedAddCommGroup` in `Mathlib`; Horn and Johnson (2012, Definition 5.1.1)): (1) *Scalar field*: When $V$ is a *real* vector space (such as $ℝ^{m}$, where $c𝒂$ is defined only for $c \in ℝ$), property 1 quantifies over $c \in ℝ$, whereas on a complex vector space (such as $ℂ^{m}$) it quantifies over $c \in ℂ$. (2) *Automatic non-negativity and* $\rho(𝟎) = 0$: Every seminorm automatically satisfies $\rho(𝟎) = 0$ and $\rho(𝒂) \ge 0$ for all $𝒂 \in V$: setting $c = 0$ in property 1 gives $\rho(𝟎) = \rho(0\cdot 𝒂) = \vert0\vert\rho(𝒂) = 0$, and combining properties 2 and 1 ($c = -1$) gives $0 = \rho(𝟎) = \rho(𝒂 + (-𝒂)) \le \rho(𝒂) + \rho(-𝒂) = 2\rho(𝒂)$, forcing $\rho(𝒂) \ge 0$ (together with the reverse triangle inequality $\vert\rho(𝒂) - \rho(𝒃)\vert \le \rho(𝒂 - 𝒃)$ and, for norms, the equivalence $\rho(𝒂) = 0 \iff 𝒂 = 𝟎$).

**Note.** Section A.22 Vector Norms. Source passage: Appendix_A/Appendix_A.md, lines 1063-1069; manuscript p. 976-977.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm)

**Depends on:** Definition (A.4 scalar product vector inner product and orthogonality), Definition (A.22 vector norm and seminorm)

**Statement.**
The typical norm used for Euclidean space $ℝ^{m}$ is the **Euclidean norm**

$$
    \Vert 𝒂\Vert=\left(𝒂^{\prime} 𝒂\right)^{1 / 2}=\left(\sum _ {i=1}^{m} \mkern0mu a _ {i}^{2}\right)^{1 / 2} .
$$

An alternative norm is the $p$-norm (for $p \geq 1$ )

$$
    \Vert 𝒂\Vert _ {p}=\left(\sum _ {i=1}^{m}\left\vert a _ {i}\right\vert^{p}\right)^{1 / p} .
$$

Special cases include the Euclidean norm $(p=2)$, the 1-norm

$$
    \Vert 𝒂\Vert _ {1}=\sum _ {i=1}^{m}\left\vert a _ {i}\right\vert
$$

and the sup-norm

$$
    \Vert 𝒂\Vert _ {\infty}=\max \left(\left\vert a _ {1}\right\vert, \ldots,\left\vert a _ {m}\right\vert\right) .
$$

For real numbers $(m=1)$ these norms coincide.

**Note (addendum).** Mathematical completion: Verification that $\Vert\cdot\Vert _ {p}$ ($1 \le p \lt \infty$) and $\Vert\cdot\Vert _ {\infty}$ satisfy all three axioms of `Definition (A.22 vector norm and seminorm)` on $ℝ^{m}$ ($m \ge 1$; on $ℂ^{m}$, write the Euclidean norm as $(𝒂^{\ast}𝒂)^{1/2} = (\sum _ {i=1}^{m}\vert a _ {i}\vert^{2})^{1/2}$ rather than $(𝒂^{\prime}𝒂)^{1/2}$; Horn and Johnson (2012, Eq. (5.2.4))): homogeneity $\Vert c𝒂\Vert _ {p} = (\sum _ {i=1}^{m}\vert c\vert^{p}\vert a _ {i}\vert^{p})^{1/p} = \vert c\vert\thinspace\Vert 𝒂\Vert _ {p}$ (and $\Vert c𝒂\Vert _ {\infty} = \vert c\vert\thinspace\Vert 𝒂\Vert _ {\infty}$) and definiteness $\Vert 𝒂\Vert _ {p} = 0 \iff \vert a _ {i}\vert = 0\mkern5mu \forall i \iff 𝒂 = 𝟎$ hold directly, while the triangle inequality $\Vert 𝒂 + 𝒃\Vert _ {p} \le \Vert 𝒂\Vert _ {p} + \Vert 𝒃\Vert _ {p}$ is Minkowski's inequality (`Result (Minkowski's Inequality B.13)`) for $1 \le p \lt \infty$ and $\max _ {i}\vert a _ {i} + b _ {i}\vert \le \max _ {i}(\vert a _ {i}\vert + \vert b _ {i}\vert) \le \Vert 𝒂\Vert _ {\infty} + \Vert 𝒃\Vert _ {\infty}$ for $p = \infty$ (moreover, $\Vert 𝒂\Vert _ {\infty} \le \Vert 𝒂\Vert _ {p} \le m^{1/p}\Vert 𝒂\Vert _ {\infty}$ yields $\lim _ {p \to \infty}\Vert 𝒂\Vert _ {p} = \Vert 𝒂\Vert _ {\infty}$). The condition $p \ge 1$ is essential: for $0 \lt p \lt 1$, $\Vert\cdot\Vert _ {p}$ violates the triangle inequality when $m \ge 2$ (e.g., $\Vert(1, 0)^{\prime} + (0, 1)^{\prime}\Vert _ {1/2} = 4 \gt 2 = \Vert(1, 0)^{\prime}\Vert _ {1/2} + \Vert(0, 1)^{\prime}\Vert _ {1/2}$).

**Note.** Section A.22 Vector Norms. Source passage: Appendix_A/Appendix_A.md, lines 1071-1095; manuscript p. 977.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.23 Frobenius norm)

**Depends on:** Definition (A.5 trace), Definition (A.21 vec operator), Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm)

**Statement.**
Two common norms used for matrix spaces are the **Frobenius norm** and the **spectral norm**. We will use $\Vert 𝑨\Vert _ {F}$ for the Frobenius and $\Vert 𝑨\Vert$ for the spectral norm. The spectral norm is more widely used.

The **Frobenius norm** of an $m \times k$ matrix $𝑨$ is the Euclidean norm applied to its elements

$$
    \Vert 𝑨\Vert _ {F}=\Vert\mathop{\mathrm{vec}}\nolimits(𝑨)\Vert=\left(\mathop{\mathrm{tr}}\nolimits\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\left(\sum _ {i=1}^{m} \mkern0mu \sum _ {j=1}^{k} \mkern0mu a _ {i j}^{2}\right)^{1 / 2} .
$$

**Note (addendum).** Mathematical completion: For $𝑨 = (a _ {ij}) \in ℝ^{m \times k}$ ($m, k \ge 1$; over $ℂ^{m \times k}$, replace $𝑨^{\prime}𝑨$ by $𝑨^{\ast}𝑨$ and $a _ {i j}^{2}$ by $\vert a _ {ij}\vert^{2}$), the $j$-th diagonal entry of $𝑨^{\prime}𝑨$ is $\sum _ {i=1}^{m} a _ {ij}^{2}$, so $\mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨) = \sum _ {j=1}^{k}\sum _ {i=1}^{m} a _ {ij}^{2} = \Vert\mathop{\mathrm{vec}}\nolimits(𝑨)\Vert^{2}$, confirming all three equalities in the display (`Matrix.frobenius_norm_def` in `Mathlib`; Horn and Johnson (2012, Section 5.6)). Because $\mathop{\mathrm{vec}}\nolimits : ℝ^{m \times k} \to ℝ^{mk}$ is a linear isomorphism (`Definition (A.21 vec operator)`), $\Vert\cdot\Vert _ {F}$ inherits all three norm axioms of `Definition (A.22 vector norm and seminorm)` directly from the Euclidean vector norm on $ℝ^{m k}$, is invariant under two-sided orthogonal multiplication ($\Vert{𝑼𝑨𝑽}^{\prime}\Vert _ {F} = \Vert 𝑨\Vert _ {F}$ for $𝑼^{\prime}𝑼 = 𝑰 _ {m}, 𝑽^{\prime}𝑽 = 𝑰 _ {k}$), and is sub-multiplicative ($\Vert{𝑨𝑩}\Vert _ {F} \le \Vert 𝑨\Vert _ {F}\Vert 𝑩\Vert _ {F}$; `Result (Schwarz Matrix Inequality B.15)`), although it is *not* an induced matrix norm whenever $\min(m, k) \ge 2$ since $\Vert 𝑰 _ {k}\Vert _ {F} = \sqrt{k} \ne 1$.

**Note.** Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1099-1105; manuscript p. 977.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.23 Frobenius norm of a symmetric matrix)

**Depends on:** Definition (A.5 trace), Result (A.5 trace of a matrix product), Theorem A.3, Definition (A.23 Frobenius norm)

**Regime.** Deterministic; m x m real symmetric matrix A with eigenvalues lambda_1, ..., lambda_m.

**Delivers.** Eigenvalue representation &#124;&#124;A&#124;&#124;\_F = (sum\_{ell=1}^m lambda_ell^2)^{1/2} in (A.16).

**Statement.**
When $m \times m 𝑨$ is real symmetric then

$$
    \Vert 𝑨\Vert _ {F}=\left(\sum _ {\ell=1}^{m} \mkern0mu \lambda _ {\ell}^{2}\right)^{1 / 2}
$$

where $\lambda _ {\ell}, \ell=1, \ldots, m$ are the eigenvalues of $𝑨$.

**Proof.**
To see this, by the spectral decomposition $𝑨=𝑯 \boldsymbol{\Lambda} 𝑯^{\prime}$ with $𝑯^{\prime} 𝑯=𝑰$ and $\boldsymbol{\Lambda}=\mathop{\mathrm{diag}}\nolimits\left\lbrace\lambda _ {1}, \ldots, \lambda _ {m}\right\rbrace$, so

$$
    \Vert 𝑨\Vert _ {F}=\left(\mathop{\mathrm{tr}}\nolimits\left(𝑯 \boldsymbol{\Lambda} 𝑯^{\prime} 𝑯 \boldsymbol{\Lambda} 𝑯^{\prime}\right)\right)^{1 / 2}=(\mathop{\mathrm{tr}}\nolimits(\boldsymbol{\Lambda} \boldsymbol{\Lambda}))^{1 / 2}=\left(\sum _ {\ell=1}^{m} \mkern0mu \lambda _ {\ell}^{2}\right)^{1 / 2} . \qquad (\text{A.16})
$$

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ and $𝑨 = 𝑨^{\prime} \in ℝ^{m \times m}$. In the printed derivation (A.16), the first step uses symmetry $𝑨^{\prime}𝑨 = 𝑨^{2} = (\boldsymbol{H\Lambda H}^{\prime})(\boldsymbol{H\Lambda H}^{\prime})$ (`Theorem A.3`), the second step uses $𝑯^{\prime}𝑯 = 𝑰 _ {m}$ together with cyclic trace invariance (`Result (A.5 trace of a matrix product)`): $\mathop{\mathrm{tr}}\nolimits(\boldsymbol{H\Lambda}^{2}𝑯^{\prime}) = \mathop{\mathrm{tr}}\nolimits(𝑯^{\prime}\boldsymbol{H\Lambda}^{2}) = \mathop{\mathrm{tr}}\nolimits(\boldsymbol{\Lambda}^{2})$, and $\mathop{\mathrm{tr}}\nolimits(\boldsymbol{\Lambda}^{2}) = \sum _ {\ell=1}^{m} \lambda _ {\ell}^{2}$. Symmetry (more generally normality $𝑨^{\ast}𝑨 = 𝑨𝑨^{\ast}$ with $\vert\lambda _ {\ell}\vert^{2}$; Horn and Johnson (2012, Theorem 2.5.3)) cannot be dropped: for non-symmetric $𝑨 = \bigl[\substack{0\cr 0}\mkern4mu \substack{1\cr 0}\bigr]$, $\lambda _ {1} = \lambda _ {2} = 0$ gives $(\sum _ {\ell=1}^{2} \lambda _ {\ell}^{2})^{1/2} = 0 \lt 1 = \Vert 𝑨\Vert _ {F}$ (by Schur's inequality, $\sum _ {\ell=1}^{m} \vert\lambda _ {\ell}\vert^{2} \le \Vert 𝑨\Vert _ {F}^{2}$ always holds, with equality iff $𝑨$ is normal).

**Note.** The derivation ('To see this, by the spectral decomposition ...') immediately follows the claim and ends with (A.16). Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1107-1113; proof lines 1114-1118; manuscript p. 977.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3247-L3288)

---

### Result (A.23 Frobenius norm of an outer product)

**Depends on:** Result (A.5 trace of a matrix product), Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm), Definition (A.23 Frobenius norm)

**Regime.** Deterministic; m x 1 real vectors a and b.

**Delivers.** Outer-product Frobenius norm identities &#124;&#124;ab'&#124;&#124;\_F = &#124;&#124;a&#124;&#124; &#124;&#124;b&#124;&#124; and &#124;&#124;aa'&#124;&#124;\_F = &#124;&#124;a&#124;&#124;^2 in (A.17).

**Statement.**
A useful calculation is for any $m \times 1$ vectors $𝒂$ and $𝒃$, using (A.1),

$$
    \left\Vert 𝒂 𝒃^{\prime}\right\Vert _ {F}=\mathop{\mathrm{tr}}\nolimits\left(𝒃 𝒂^{\prime} 𝒂 𝒃^{\prime}\right)^{1 / 2}=\left(𝒃^{\prime} 𝒃 𝒂^{\prime} 𝒂\right)^{1 / 2}=\Vert 𝒂\Vert\Vert 𝒃\Vert
$$

and in particular

$$
    \left\Vert 𝒂 𝒂^{\prime}\right\Vert _ {F}=\Vert 𝒂\Vert^{2} . \qquad (\text{A.17})
$$

**Referenced equations:**

$$
    \mathop{\mathrm{tr}}\nolimits(𝑨 𝑩)=\mathop{\mathrm{tr}}\nolimits(𝑩 𝑨) . \qquad (\text{A.1})
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (rectangular extension and complete verification): Although stated for $m \times 1$ vectors $𝒂$ and $𝒃$, the identity $\Vert{𝒂𝒃}^{\prime}\Vert _ {F} = \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert$ holds for arbitrary dimensions $𝒂 \in ℝ^{m}$ and $𝒃 \in ℝ^{k}$ ($m, k \ge 1$, so $𝒂𝒃^{\prime} \in ℝ^{m \times k}$). *Proof*: By `Definition (A.23 Frobenius norm)` and $(𝑿𝒀)^{\prime} = 𝒀^{\prime}𝑿^{\prime}$, $\Vert{𝒂𝒃}^{\prime}\Vert _ {F}^{2} = \mathop{\mathrm{tr}}\nolimits((𝒂𝒃^{\prime})^{\prime}(𝒂𝒃^{\prime})) = \mathop{\mathrm{tr}}\nolimits(𝒃𝒂^{\prime}𝒂𝒃^{\prime})$; applying `Result (A.5 trace of a matrix product)` to $𝒃𝒂^{\prime}𝒂 \in ℝ^{k \times 1}$ and $𝒃^{\prime} \in ℝ^{1 \times k}$ (whose ${1 \times 1}$ product equals its trace) gives $\mathop{\mathrm{tr}}\nolimits((𝒃𝒂^{\prime}𝒂)𝒃^{\prime}) = \mathop{\mathrm{tr}}\nolimits(𝒃^{\prime}𝒃𝒂^{\prime}𝒂) = (𝒃^{\prime}𝒃)(𝒂^{\prime}𝒂) = \Vert 𝒂\Vert^{2}\Vert 𝒃\Vert^{2}$ (equivalently, $\sum _ {i=1}^{m}\sum _ {j=1}^{k}(a _ {i}b _ {j})^{2} = (\sum _ {i=1}^{m} a _ {i}^{2})(\sum _ {j=1}^{k} b _ {j}^{2}){}$), and taking non-negative square roots yields $\Vert{𝒂𝒃}^{\prime}\Vert _ {F} = \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert$ and (A.17) at $𝒃 = 𝒂$.

**Note.** The single-sentence statement writes out the intermediate trace steps $\mathop{\mathrm{tr}}\nolimits(𝒃𝒂^{\prime}𝒂𝒃^{\prime})^{1/2}=(𝒃^{\prime}𝒃𝒂^{\prime}𝒂)^{1/2}=\Vert 𝒂\Vert\Vert 𝒃\Vert$ directly using (A.1). Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1120-1130; manuscript p. 977.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3301-L3308)

---

### Definition (A.23 spectral norm)

**Depends on:** Definition (A.9 characteristic equation eigenvalues and eigenvectors), Definition (A.12 singular values)

**Statement.**
The **spectral norm** of an $m \times k$ real matrix $𝑨$ is its largest singular value

$$
    \Vert 𝑨\Vert=\sigma _ {\max }(𝑨)=\left(\lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}
$$

where $\lambda _ {\max }(𝑩)$ denotes the largest eigenvalue of the matrix $𝑩$. Notice that

$$
    \lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)=\left\Vert 𝑨^{\prime} 𝑨\right\Vert
$$

so

$$
    \Vert 𝑨\Vert=\left\Vert 𝑨^{\prime} 𝑨\right\Vert^{1 / 2} .
$$

If $𝑨$ is $m \times m$ and symmetric with eigenvalues $\lambda _ {j}$ then $\Vert 𝑨\Vert=\max _ {j \leq m}\left\vert\lambda _ {j}\right\vert$.

**Note (addendum).** Mathematical completion (verification of the three stated spectral-norm identities): Let $𝑨 \in ℝ^{m \times k}$ ($m, k \ge 1$; Horn and Johnson (2012, Example 5.6.6)). (1) Because $𝑨^{\prime}𝑨 \ge 0$ (`Theorem A.4` item 1), all its eigenvalues are real and non-negative (`Theorem A.4` item 4), so $\Vert 𝑨\Vert := (\lambda _ {\max}(𝑨^{\prime}𝑨))^{1/2} \ge 0$ is well-defined, and item 4 of `Theorem A.2` gives $\Vert 𝑨^{\prime}\Vert = (\lambda _ {\max}(𝑨𝑨^{\prime}))^{1/2} = \Vert 𝑨\Vert$. (2) *Proof of* $\lambda _ {\max}(𝑨^{\prime}𝑨) = \Vert 𝑨^{\prime}𝑨\Vert$ ($C^{\ast}$*-identity)*: Set $𝑴 := 𝑨^{\prime}𝑨 \ge 0$; by `Theorem A.3` and `Theorem A.4`, $𝑴 = 𝑯𝑫𝑯^{\prime}$ with $𝑯^{\prime}𝑯 = 𝑰 _ {k}$ and $d _ {j} \ge 0$, so $𝑴^{\prime}𝑴 = 𝑴^{2} = 𝑯𝑫^{2}𝑯^{\prime}$ has largest eigenvalue $\lambda _ {\max}(𝑴^{2}) = \max _ {1 \le j \le k} d _ {j}^{2} = (\max _ {1 \le j \le k} d _ {j})^{2} = (\lambda _ {\max}(𝑴))^{2}$, giving $\Vert 𝑨^{\prime}𝑨\Vert = \lambda _ {\max}(𝑴^{2})^{1/2} = \lambda _ {\max}(𝑨^{\prime}𝑨) = \Vert 𝑨\Vert^{2}$ and hence $\Vert 𝑨\Vert = \Vert 𝑨^{\prime}𝑨\Vert^{1/2}$. (3) *Symmetric case*: If $𝑨 = 𝑨^{\prime} \in ℝ^{m \times m}$ has real eigenvalues $\lambda _ {1}, \dots, \lambda _ {m}$ (`Theorem A.3`), then $𝑨^{\prime}𝑨 = 𝑨^{2} = \boldsymbol{H\Lambda}^{2}𝑯^{\prime}$ has eigenvalues $\lambda _ {1}^{2}, \dots, \lambda _ {m}^{2}$, so $\Vert 𝑨\Vert = (\max _ {1 \le j \le m} \lambda _ {j}^{2})^{1/2} = \max _ {1 \le j \le m} \vert\lambda _ {j}\vert$ (symmetry is essential: $𝑨 = \bigl[\substack{0\cr 0}\mkern4mu \substack{2\cr 0}\bigr]$ has $\max _ {j}\vert\lambda _ {j}\vert = 0 \lt 2 = \Vert 𝑨\Vert$).

**Note.** Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1132-1150; manuscript p. 977-978.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.23 equivalence of spectral and Frobenius norms)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Theorem A.2, Theorem A.4, Definition (A.23 Frobenius norm), Result (A.23 Frobenius norm of an outer product), Definition (A.23 spectral norm)

**Regime.** Deterministic; m x k real matrix A of rank r (and rank-1 outer product ab' in the opening identity).

**Delivers.** Norm-equivalence bounds &#124;&#124;A&#124;&#124; <= &#124;&#124;A&#124;&#124;\_F <= sqrt(r) &#124;&#124;A&#124;&#124; in (A.18)-(A.19), with equality when rank(A) = 1.

**Statement.**
The Frobenius and spectral norms are closely related. They are equivalent when applied to a matrix of rank 1, because $\left\Vert 𝒂 𝒃^{\prime}\right\Vert=\Vert 𝒂\Vert\Vert 𝒃\Vert=\left\Vert 𝒂 𝒃^{\prime}\right\Vert _ {F}$.
In general, for $m \times k$ matrix $𝑨$ with rank $r$

$$
    \Vert 𝑨\Vert=\left(\lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2} \leq\left(\sum _ {j=1}^{k} \lambda _ {j}\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\Vert 𝑨\Vert _ {F} . \qquad (\text{A.18})
$$

Since $𝑨^{\prime} 𝑨$ also has rank at most $r$ it has at most $r$ non-zero eigenvalues, and hence

$$
    \Vert 𝑨\Vert _ {F}=\left(\sum _ {j=1}^{k} \lambda _ {j}\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\left(\sum _ {j=1}^{r} \lambda _ {j}\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2} \leq\left(r \lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\sqrt{r}\Vert 𝑨\Vert . \qquad (\text{A.19})
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (complete proof of rank-one equality and $\text{rank-}r$ bounds (A.18)–(A.19)): Let $𝑨 \in ℝ^{m \times k}$ ($m, k \ge 1$) have $\mathop{\mathrm{rank}}\nolimits(𝑨) = r \le \min(m, k)$ (Horn and Johnson (2012, Section 5.6)). (1) *Rank-one outer product*: For $𝒂 \in ℝ^{m}$ and $𝒃 \in ℝ^{k}$, if $𝒂 = 𝟎$ or $𝒃 = 𝟎$ then $\Vert{𝒂𝒃}^{\prime}\Vert = 0 = \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert = \Vert{𝒂𝒃}^{\prime}\Vert _ {F}$; otherwise $𝑴 := (𝒂𝒃^{\prime})^{\prime}(𝒂𝒃^{\prime}) = (𝒂^{\prime}𝒂)𝒃𝒃^{\prime} \in ℝ^{k \times k}$ satisfies $𝑴𝒃 = (𝒂^{\prime}𝒂)(𝒃^{\prime}𝒃)𝒃 = \Vert 𝒂\Vert^{2}\Vert 𝒃\Vert^{2}𝒃$ and $𝑴𝒖 = 𝟎$ for all $𝒖 \perp 𝒃$, so $\lambda _ {\max}(𝑴) = \Vert 𝒂\Vert^{2}\Vert 𝒃\Vert^{2}$ and $\Vert{𝒂𝒃}^{\prime}\Vert = \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert = \Vert{𝒂𝒃}^{\prime}\Vert _ {F}$ (`Result (A.23 Frobenius norm of an outer product)`). (2) *Proof of (A.18)–(A.19)*: If $r = 0$, $𝑨 = 𝟎$ and ${0 \le 0 \le 0}$. For $r \ge 1$, $𝑨^{\prime}𝑨 \in ℝ^{k \times k}$ satisfies $𝑨^{\prime}𝑨 \ge 0$ (`Theorem A.4` item 1) and $\mathop{\mathrm{rank}}\nolimits(𝑨^{\prime}𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨) = r$ (`Definition (A.6 matrix rank nonsingularity and inverse)`), so by items 4 and 5 of `Theorem A.4` its ordered eigenvalues satisfy $\lambda _ {1}(𝑨^{\prime}𝑨) \ge \dots \ge \lambda _ {r}(𝑨^{\prime}𝑨) \gt 0 = \lambda _ {r+1}(𝑨^{\prime}𝑨) = \dots = \lambda _ {k}(𝑨^{\prime}𝑨)$, while item 2 of `Theorem A.2` and `Definition (A.23 Frobenius norm)` give $\sum _ {j=1}^{k} \lambda _ {j}(𝑨^{\prime}𝑨) = \mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨) = \Vert 𝑨\Vert _ {F}^{2}$. Since $\lambda _ {j}(𝑨^{\prime}𝑨) \ge 0$, $\lambda _ {1}(𝑨^{\prime}𝑨) \le \sum _ {j=1}^{r} \lambda _ {j}(𝑨^{\prime}𝑨) = \Vert 𝑨\Vert _ {F}^{2} \le r\lambda _ {1}(𝑨^{\prime}𝑨)$; taking non-negative square roots yields $\Vert 𝑨\Vert \le \Vert 𝑨\Vert _ {F} \le \sqrt{r}\thinspace\Vert 𝑨\Vert \le \sqrt{\min(m, k)}\thinspace\Vert 𝑨\Vert$ (with equality on the left iff $r \le 1$, and equality $\Vert 𝑨\Vert _ {F} = \sqrt{r}\thinspace\Vert 𝑨\Vert$ iff $\sigma _ {1}(𝑨) = \dots = \sigma _ {r}(𝑨){}$).

**Note.** Displays (A.18) and (A.19) in the statement write out the intermediate eigenvalue inequalities directly. Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1152-1163; manuscript p. 978.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3431-L3545). Also: [`result_A_23_equivalence_spectral_frobenius_norms_equality_cases`](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3547-L3665)

---

### Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms)

**Depends on:** Definition (A.4 matrix multiplication), Definition (A.22 vector norm and seminorm)

**Statement.**
Given any vector norm $\Vert 𝒂\Vert$ the **induced matrix norm** is defined as

$$
    \Vert 𝑨\Vert=\sup _ {𝒙^{\prime} 𝒙=1}\Vert 𝑨 𝒙\Vert=\sup _ {𝒙 \neq 0} \frac{\Vert 𝑨 𝒙\Vert}{\Vert 𝒙\Vert} .
$$

For any vector $𝒙$ by the definition of the induced norm $\Vert 𝑨 𝒙\Vert \leq\Vert 𝑨\Vert\Vert 𝒙\Vert$, a property which is called **consistent norms**.

A matrix norm which satisfies this property is called a **sub-multiplicative norm** and is a matrix form of the Schwarz inequality.

**Note (addendum).** The display defining the induced matrix norm for a general vector norm $\Vert\cdot\Vert$ (as well as the displays in Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)) writes the constraint under $\sup$ as $𝒙^{\prime}𝒙=1$, which is the Euclidean unit sphere rather than $\Vert 𝒙\Vert=1$. For a non-Euclidean vector norm $\Vert\cdot\Vert$, $\sup _ {𝒙\neq 0}\Vert 𝑨𝒙\Vert/\Vert 𝒙\Vert$ equals $\sup _ {\Vert 𝒙\Vert=1}\Vert 𝑨𝒙\Vert$, not $\sup _ {𝒙^{\prime}𝒙=1}\Vert 𝑨𝒙\Vert$ (for instance, under $\Vert\cdot\Vert _ 1$ on $ℝ^2$, $\sup _ {𝒙^{\prime}𝒙=1}\Vert 𝑰 _ 2𝒙\Vert _ 1=\sqrt{2}\neq 1$). In the sliced statement, "this property" in the sub-multiplicative-norm sentence refers to $\Vert{𝑨𝑩}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝑩\Vert$ (the display in `Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)`), not to the consistency inequality $\Vert{𝑨𝒙}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝒙\Vert$.

**Note (addendum).** Mathematical completion (finiteness, attainment, and rectangular domain/codomain norms): For rectangular $𝑨 \in ℝ^{m \times k}$ ($m, k \ge 1$), the induced operator norm pairs a vector norm $\Vert\cdot\Vert _ {\alpha}$ on $ℝ^{k}$ with a vector norm $\Vert\cdot\Vert _ {\beta}$ on $ℝ^{m}$ via $\Vert 𝑨\Vert _ {\alpha \to \beta} := \sup _ {\Vert 𝒙\Vert _ {\alpha}=1}\Vert{𝑨𝒙}\Vert _ {\beta} = \sup _ {𝒙 \ne 𝟎}\frac{\Vert{𝑨𝒙}\Vert _ {\beta}}{\Vert 𝒙\Vert _ {\alpha}}$ (correcting $𝒙^{\prime}𝒙 = 1$ to $\Vert 𝒙\Vert _ {\alpha} = 1$; see addendum and Horn and Johnson (2012, Definition 5.6.1)). *Well-posedness (finiteness and attainment of* $\sup$): For any vector norm $\Vert\cdot\Vert$ on $ℝ^{k}$, triangle inequality and homogeneity give $\Vert 𝒙\Vert = \Vert\sum _ {j=1}^{k} x _ {j}𝒆 _ {j}\Vert \le (\max _ {1 \le j \le k}\Vert 𝒆 _ {j}\Vert)\Vert 𝒙\Vert _ {1}$ and $\vert\Vert 𝒙\Vert - \Vert 𝒚\Vert\vert \le \Vert 𝒙 - 𝒚\Vert$, so $\Vert\cdot\Vert$ is continuous on $ℝ^{k}$. On the compact $\ell _ {1}$-sphere $S _ {1} := \lbrace 𝒖 \in ℝ^{k} : \Vert 𝒖\Vert _ {1} = 1\rbrace$ (closed and bounded in $ℝ^{k}$), continuity and definiteness ($𝟎 \notin S _ {1} \implies \Vert 𝒖\Vert \gt 0$) yield $c _ {\ast} := \min _ {𝒖 \in S _ {1}}\Vert 𝒖\Vert \gt 0$, so $\Vert 𝒙\Vert _ {1} \le c _ {\ast}^{-1}\Vert 𝒙\Vert$ for all $𝒙 \in ℝ^{k}$. Hence $S _ {\alpha} := \lbrace 𝒙 \in ℝ^{k} : \Vert 𝒙\Vert _ {\alpha} = 1\rbrace$ is closed and bounded (compact), and the continuous function $𝒙 \mapsto \Vert{𝑨𝒙}\Vert _ {\beta}$ attains a finite maximum on $S _ {\alpha}$. Scale invariance $\frac{\Vert{𝑨𝒙}\Vert _ {\beta}}{\Vert 𝒙\Vert _ {\alpha}} = \Vert 𝑨(𝒙/\Vert 𝒙\Vert _ {\alpha})\Vert _ {\beta}$ equates the two suprema, and the consistent-norm bound $\Vert{𝑨𝒙}\Vert _ {\beta} \le \Vert 𝑨\Vert _ {\alpha \to \beta}\Vert 𝒙\Vert _ {\alpha}$ holds at $𝒙 = 𝟎$ (${0 \le 0}$) and for $𝒙 \ne 𝟎$ by multiplying $\frac{\Vert{𝑨𝒙}\Vert _ {\beta}}{\Vert 𝒙\Vert _ {\alpha}} \le \Vert 𝑨\Vert _ {\alpha \to \beta}$ by $\Vert 𝒙\Vert _ {\alpha} \gt 0$.

**Note.** Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1165-1169, 1177-1177, 1185-1185; manuscript p. 978.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)

**Depends on:** Definition (A.3 matrix addition), Definition (A.4 matrix multiplication), Definition (A.22 vector norm and seminorm), Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms)

**Regime.** Deterministic; conformable matrices A and B under an induced matrix norm &#124;&#124;.&#124;&#124;.

**Delivers.** Triangle inequality &#124;&#124;A + B&#124;&#124; <= &#124;&#124;A&#124;&#124; + &#124;&#124;B&#124;&#124; and sub-multiplicativity &#124;&#124;AB&#124;&#124; <= &#124;&#124;A&#124;&#124; &#124;&#124;B&#124;&#124; for induced matrix norms.

**Statement.**
To see that this is a norm we need to check that it satisfies the triangle inequality. Indeed

$$
    \Vert 𝑨+𝑩\Vert=\sup _ {𝒙^{\prime} 𝒙=1}\Vert 𝑨 𝒙+𝑩 𝒙\Vert \leq \sup _ {𝒙^{\prime} 𝒙=1}\Vert 𝑨 𝒙\Vert+\sup _ {𝒙^{\prime} 𝒙=1}\Vert 𝑩 𝒙\Vert=\Vert 𝑨\Vert+\Vert 𝑩\Vert .
$$

Let $𝑨$ and $𝑩$ be conformable and $\Vert 𝑨\Vert$ an induced matrix norm. Then using the property of consistent norms

$$
    \Vert{𝑨𝑩}\Vert=\sup _ {𝒙^{\prime} 𝒙=1}\Vert{𝑨𝑩𝒙}\Vert \leq \sup _ {𝒙^{\prime} 𝒙=1}\Vert 𝑨\Vert\Vert 𝑩 𝒙\Vert=\Vert 𝑨\Vert\Vert 𝑩\Vert .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (verification of all three norm axioms and sub-multiplicativity under $\Vert 𝒙\Vert = 1$): Replacing the printed constraint $𝒙^{\prime}𝒙 = 1$ by the inducing unit sphere $\Vert 𝒙\Vert = 1$ (see addendum on `Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms)`; Horn and Johnson (2012, Theorem 5.6.2)), let $𝑨, 𝑩 \in ℝ^{m \times k}$ and $𝑪 \in ℝ^{k \times n}$ (with compatible vector norms on $ℝ^{n}, ℝ^{k}, ℝ^{m}$): (1) *Homogeneity*: $\Vert c𝑨\Vert = \sup _ {\Vert 𝒙\Vert=1}\Vert c𝑨𝒙\Vert = \sup _ {\Vert 𝒙\Vert=1}\vert c\vert\thinspace\Vert{𝑨𝒙}\Vert = \vert c\vert\sup _ {\Vert 𝒙\Vert=1}\Vert{𝑨𝒙}\Vert = \vert c\vert\thinspace\Vert 𝑨\Vert$. (2) *Definiteness*: If $\Vert 𝑨\Vert = 0$, then for each standard basis vector $𝒆 _ {j} \in ℝ^{k}$ ($\Vert 𝒆 _ {j}\Vert \gt 0$), consistent norms give $0 \le \Vert 𝒂 _ {j}\Vert = \Vert{𝑨𝒆} _ {j}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝒆 _ {j}\Vert = 0$, forcing $𝒂 _ {j} = 𝟎$ for every column $j = 1, \dots, k$ and hence $𝑨 = 𝟎$. (3) *Triangle inequality*: For every $\Vert 𝒙\Vert = 1$, $\Vert(𝑨 + 𝑩)𝒙\Vert \le \Vert{𝑨𝒙}\Vert + \Vert{𝑩𝒙}\Vert \le \Vert 𝑨\Vert + \Vert 𝑩\Vert$; taking $\sup _ {\Vert 𝒙\Vert=1}$ yields $\Vert 𝑨 + 𝑩\Vert \le \Vert 𝑨\Vert + \Vert 𝑩\Vert$. (4) *Sub-multiplicativity*: For every $𝒙 \in ℝ^{n}$ with $\Vert 𝒙\Vert = 1$, applying the consistent-norm bound twice gives $\Vert{𝑨𝑪𝒙}\Vert \le \Vert 𝑨\Vert\thinspace\Vert{𝑪𝒙}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝑪\Vert\thinspace\Vert 𝒙\Vert = \Vert 𝑨\Vert\thinspace\Vert 𝑪\Vert$, and taking $\sup _ {\Vert 𝒙\Vert=1}$ gives $\Vert{𝑨𝑪}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝑪\Vert$ (note also $\Vert 𝑰 _ {k}\Vert = 1$, whereas non-induced vector norms on matrices need not be sub-multiplicative: $\Vert 𝑴\Vert _ {\max} := \max _ {i,j}\vert m _ {ij}\vert$ fails sub-multiplicativity on $𝑬 = \bigl[\substack{1\cr 1}\mkern4mu \substack{1\cr 1}\bigr]$, since $\Vert 𝑬^{2}\Vert _ {\max} = 2 \gt 1 = \Vert 𝑬\Vert _ {\max}^{2}$; Horn and Johnson (2012, Eq. (5.6.0.3))).

**Note.** Both displays write out the supremum bounds directly from the vector triangle inequality and consistent-norm property; as noted in Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms), both print $𝒙^{\prime}𝒙=1$ under $\sup$ in place of $\Vert 𝒙\Vert=1$. Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1171-1175, 1179-1183; manuscript p. 978.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3378-L3393)

---

### Result (A.23 spectral norm induced by the Euclidean norm)

**Depends on:** Result (A.15 quadratic form and trace extrema), Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm), Definition (A.23 spectral norm), Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms), Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)

**Regime.** Deterministic; m x k real matrix A under the Euclidean vector norm.

**Delivers.** Identification of the Euclidean-induced matrix norm with the spectral norm &#124;&#124;A&#124;&#124;, yielding consistency with the Euclidean vector norm and sub-multiplicativity.

**Statement.**
The matrix norm induced by the Euclidean vector norm is the spectral norm.

It follows that the spectral norm is consistent with the Euclidean norm and is sub-multiplicative.

**Proof.**
Indeed,

$$
    \sup _ {𝒙^{\prime} 𝒙=1}\Vert 𝑨 𝒙\Vert^{2}=\sup _ {𝒙^{\prime} 𝒙=1} 𝒙^{\prime} 𝑨^{\prime} 𝑨 𝒙=\lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)=\Vert 𝑨\Vert^{2} .
$$

**Note (addendum).** Mathematical completion: Assume $m, k \ge 1$ and $𝑨 \in ℝ^{m \times k}$ (Horn and Johnson (2012, Example 5.6.6)). Under the Euclidean norms on $ℝ^{k}$ and $ℝ^{m}$, the inducing unit sphere $\lbrace 𝒙 \in ℝ^{k} : \Vert 𝒙\Vert _ {2} = 1\rbrace$ coincides with $\lbrace 𝒙 \in ℝ^{k} : 𝒙^{\prime}𝒙 = 1\rbrace$. Because $u \mapsto u^{2}$ is continuous and strictly increasing on $[0, \infty)$, $(\sup _ {𝒙^{\prime}𝒙=1}\Vert{𝑨𝒙}\Vert _ {2})^{2} = \sup _ {𝒙^{\prime}𝒙=1}\Vert{𝑨𝒙}\Vert _ {2}^{2} = \sup _ {𝒙^{\prime}𝒙=1}𝒙^{\prime}𝑨^{\prime}𝑨𝒙$; since $𝑨^{\prime}𝑨 \in ℝ^{k \times k}$ is real symmetric (`Theorem A.4` item 1), `Result (A.15 quadratic form and trace extrema)` (Horn and Johnson (2012, Theorem 4.2.2)) shows the maximum is attained and equals $\lambda _ {\max}(𝑨^{\prime}𝑨) = \Vert 𝑨\Vert^{2}$ (`Definition (A.23 spectral norm)`), and taking non-negative square roots proves $\sup _ {\Vert 𝒙\Vert _ {2}=1}\Vert{𝑨𝒙}\Vert _ {2} = \Vert 𝑨\Vert$. Combining `Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms)`, `Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)`, and `Result (A.23 equivalence of spectral and Frobenius norms)` then yields Euclidean consistency $\Vert{𝑨𝒙}\Vert _ {2} \le \Vert 𝑨\Vert\thinspace\Vert 𝒙\Vert _ {2}$ and the sub-multiplicative chain $\Vert{𝑨𝑩}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝑩\Vert \le \Vert 𝑨\Vert _ {F}\Vert 𝑩\Vert _ {F}$ for all conformable $𝑨 \in ℝ^{m \times k}$ and $𝑩 \in ℝ^{k \times n}$.

**Note.** The single-display derivation ('Indeed, ...') sits between the opening claim and the concluding sentence. Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1187-1187, 1194-1194; proof lines 1188-1192; manuscript p. 978.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3395-L3429)

---

[Previous part](part_05.md) · End of [`appendix_a`](../appendix_a.md)
