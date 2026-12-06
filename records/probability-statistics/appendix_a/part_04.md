[Probability and Statistics: records](../README.md) / [`appendix_a`](../appendix_a.md) / part 4 of 4

### Definition (A.11 scalar)

**Depends on:** none

**Statement.**
A **scalar** $a$ is a single number.

**Note.** The section opens by noting that it is an abbreviated summary and refers to Appendix A of the companion volume *Econometrics* for a more extensive review. Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 355-355; manuscript p. 379.

---

### Definition (A.11 vector)

**Depends on:** Definition (A.11 scalar)

**Statement.**
A **vector** $a$ or $𝒂$ is a $k \times 1$ list of numbers, typically arranged in a column. We write this as

$$
    𝒂=\left(\begin{array}{c}
    a _ {1} \cr
    a _ {2} \cr
    \vdots \cr
    a _ {k}
    \end{array}\right)
$$

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 356-365; manuscript p. 379.

---

### Definition (A.11 matrix)

**Depends on:** Definition (A.11 scalar), Definition (A.11 vector)

**Statement.**
A **matrix** $𝑨$ is a $k \times r$ rectangular array of numbers, written as

$$
    𝑨=\left[\begin{array}{cccc}
    a _ {11} & a _ {12} & \cdots & a _ {1 r} \cr
    a _ {21} & a _ {22} & \cdots & a _ {2 r} \cr
    \vdots & \vdots & & \vdots \cr
    a _ {k 1} & a _ {k 2} & \cdots & a _ {k r}
    \end{array}\right]
$$

By convention $a _ {i j}$ refers to the element in the $i^{t h}$ row and $j^{t h}$ column of $𝑨$. If $r=1$ then $𝑨$ is a column vector. If $k=1$ then $𝑨$ is a row vector. If $r=k=1$, then $𝑨$ is a scalar. Sometimes a matrix $𝑨$ is denoted by the symbol $\left(a _ {i j}\right)$.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 367-378; manuscript p. 379.

---

### Definition (A.11 transpose)

**Depends on:** Definition (A.11 vector), Definition (A.11 matrix)

**Statement.**
The **transpose** of a matrix $𝑨$, denoted $𝑨^{\prime}, 𝑨^{\top}$, or $𝑨^{t}$, is obtained by flipping the matrix on its diagonal. In most of the econometrics literature and this textbook we use $𝑨^{\prime}$. In the mathematics literature $𝑨^{\top}$ is the convention. Thus

$$
    𝑨^{\prime}=\left[\begin{array}{cccc}
    a _ {11} & a _ {21} & \cdots & a _ {k 1} \cr
    a _ {12} & a _ {22} & \cdots & a _ {k 2} \cr
    \vdots & \vdots & & \vdots \cr
    a _ {1 r} & a _ {2 r} & \cdots & a _ {k r}
    \end{array}\right]
$$

Alternatively, letting $𝑩=𝑨^{\prime}$, then $b _ {i j}=a _ {j i}$. Note that if $𝑨$ is $k \times r$, then $𝑨^{\prime}$ is $r \times k$. If $𝒂$ is a $k \times 1$ vector, then $𝒂^{\prime}$ is a $1 \times k$ row vector.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 380-391; manuscript p. 379.

---

### Definition (A.11 square matrix)

**Depends on:** Definition (A.11 matrix)

**Statement.**
A matrix is **square** if $k=r$.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 393-393; manuscript p. 380.

---

### Definition (A.11 symmetric matrix)

**Depends on:** Definition (A.11 transpose), Definition (A.11 square matrix)

**Statement.**
A square matrix is **symmetric** if $𝑨=𝑨^{\prime}$, which requires $a _ {i j}=a _ {j i}$.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 394-394; manuscript p. 380.

---

### Definition (A.11 diagonal matrix)

**Depends on:** Definition (A.11 square matrix)

**Statement.**
A square matrix is **diagonal** if the off-diagonal elements are all zero, so that $a _ {i j}=0$ if $i \neq j$.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 395-395; manuscript p. 380.

---

### Definition (A.11 identity matrix)

**Depends on:** Definition (A.11 diagonal matrix)

**Statement.**
An important diagonal matrix is the **identity matrix**, which has ones on the diagonal. The $k \times k$ identity matrix is denoted as

$$
    𝑰 _ {k}=\left[\begin{array}{cccc}
    1 & 0 & \cdots & 0 \cr
    0 & 1 & \cdots & 0 \cr
    \vdots & \vdots & & \vdots \cr
    0 & 0 & \cdots & 1
    \end{array}\right] .
$$

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 397-406; manuscript p. 380.

---

### Definition (A.11 matrix sum and scalar multiplication)

**Depends on:** Definition (A.11 scalar), Definition (A.11 matrix)

**Statement.**
The **matrix sum** of two matrices of the same dimensions is

$$
    𝑨+𝑩=\left(a _ {i j}+b _ {i j}\right) .
$$

The product of a matrix $𝑨$ and scalar $c$ is real is defined as

$$
    𝑨 c=c 𝑨=\left(a _ {i j} c\right) .
$$

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 408-418; manuscript p. 380.

---

### Definition (A.11 inner product)

**Depends on:** Definition A.5, Definition (A.11 vector), Definition (A.11 transpose)

**Statement.**
If $𝒂$ and $𝒃$ are both $k \times 1$, then their inner product is

$$
    𝒂^{\prime} 𝒃=a _ {1} b _ {1}+a _ {2} b _ {2}+\cdots+a _ {k} b _ {k}=\sum _ {j=1}^{k} a _ {j} b _ {j} .
$$

Note that $𝒂^{\prime} 𝒃=𝒃^{\prime} 𝒂$.

**Note (addendum).** Mathematical completion: Assumes $𝒂, 𝒃 \in ℝ^{k}$ ($k \ge 1$; `dotProduct` / `EuclideanSpace` in `Mathlib`, companion `hansen_2022_econometrics :: Definition (A.4 scalar product vector inner product and orthogonality)`); on $ℂ^{k}$ the Hermitian inner product must use complex conjugation $𝒂^{\ast}𝒃 := \sum _ {j=1}^{k} \overline{a _ {j}} b _ {j}$ (`hansen_2022_econometrics :: Definition (A.2 complex vectors matrices and conjugate transpose)`; Horn and Johnson (2012, Section 0.2.5)). On $ℝ^{k}$, this symmetric bilinear positive-definite form induces the Euclidean norm $\Vert 𝒂\Vert = \Vert 𝒂\Vert _ {2} := (𝒂^{\prime}𝒂)^{1/2}$ (used earlier in `Definition A.12` and `Definition (4.18 Euclidean norm)`; `hansen_2022_econometrics :: Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm)`), which satisfies the **Cauchy–Schwarz inequality** $\vert 𝒂^{\prime}𝒃\vert \le \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert$ (Horn and Johnson (2012, Theorem 5.1.4) and `hansen_2022_econometrics :: Result (Schwarz Inequality B.12)`: trivially ${0 \le 0}$ if $𝒃 = 𝟎$, and for $𝒃 \ne 𝟎$ from $0 \le \Vert 𝒂 - (𝒂^{\prime}𝒃/\Vert 𝒃\Vert^{2})𝒃\Vert^{2} = \Vert 𝒂\Vert^{2} - (𝒂^{\prime}𝒃)^{2}/\Vert 𝒃\Vert^{2}$) and the triangle inequality $\Vert 𝒂 + 𝒃\Vert = (\Vert 𝒂\Vert^{2} + 2𝒂^{\prime}𝒃 + \Vert 𝒃\Vert^{2})^{1/2} \le \Vert 𝒂\Vert + \Vert 𝒃\Vert$ (Horn and Johnson (2012, Corollary 5.1.7); `hansen_2022_econometrics :: Result (Minkowski's Inequality B.13)`). Moreover, all norms on finite-dimensional $ℝ^{k}$ are equivalent (Horn and Johnson (2012, Corollary 5.4.5)): for $\Vert 𝒂\Vert _ {1} := \sum _ {j=1}^{k} \vert a _ {j}\vert$ and $\Vert 𝒂\Vert _ {\infty} := \max _ {1 \le j \le k} \vert a _ {j}\vert$, Cauchy–Schwarz on $\sum _ {j=1}^{k} 1 \cdot \vert a _ {j}\vert$ yields $\Vert 𝒂\Vert _ {\infty} \le \Vert 𝒂\Vert _ {2} \le \Vert 𝒂\Vert _ {1} \le \sqrt{k}\Vert 𝒂\Vert _ {2} \le k\Vert 𝒂\Vert _ {\infty}$ (`hansen_2022_econometrics :: Result (Norm Equivalence B.20)`).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 420-426; manuscript p. 380.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.11 orthogonal vectors)

**Depends on:** Definition (A.11 inner product)

**Statement.**
We say that two vectors $𝒂$ and $𝒃$ are **orthogonal** if $𝒂^{\prime} 𝒃=0$.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 427-427; manuscript p. 380.

---

### Definition (A.11 conformable matrices and matrix product)

**Depends on:** Definition (A.11 vector), Definition (A.11 matrix), Definition (A.11 inner product)

**Statement.**
If $𝑨$ is $k \times r$ and $𝑩$ is $r \times s$, so that the number of columns of $𝑨$ equals the number of rows of $𝑩$, we say that $𝑨$ and $𝑩$ are **conformable**. In this event the matrix product $𝑨 𝑩$ is defined. Writing $𝑨$ as a set of row vectors and $𝑩$ as a set of column vectors (each of length $r$), then the **matrix product** is defined as

$$
    𝑨𝑩=\left[\begin{array}{cccc}
    𝒂 _ {1}^{\prime} 𝒃 _ {1} & 𝒂 _ {1}^{\prime} 𝒃 _ {2} & \cdots & 𝒂 _ {1}^{\prime} 𝒃 _ {s} \cr
    𝒂 _ {2}^{\prime} 𝒃 _ {1} & 𝒂 _ {2}^{\prime} 𝒃 _ {2} & \cdots & 𝒂 _ {2}^{\prime} 𝒃 _ {s} \cr
    \vdots & \vdots & & \vdots \cr
    𝒂 _ {k}^{\prime} 𝒃 _ {1} & 𝒂 _ {k}^{\prime} 𝒃 _ {2} & \cdots & 𝒂 _ {k}^{\prime} 𝒃 _ {s}
    \end{array}\right] .
$$

**Note (addendum).** Mathematical completion: In the displayed block array, $𝒂 _ {i} \in ℝ^{r}$ ($1 \le i \le k$) denotes the column-vector transpose of the $i$-th row of $𝑨 \in ℝ^{k \times r}$ and $𝒃 _ {j} \in ℝ^{r}$ ($1 \le j \le s$) denotes the $j$-th column of $𝑩 \in ℝ^{r \times s}$, so $(𝑨𝑩) _ {ij} = 𝒂 _ {i}^{\prime}𝒃 _ {j} = \sum _ {m=1}^{r} a _ {im}b _ {mj}$ defines $𝑨𝑩 \in ℝ^{k \times s}$ (`Matrix.mul_apply` in `Mathlib`; companion `hansen_2022_econometrics :: Definition (A.4 matrix multiplication)`). Exchanging finite sums establishes associativity $((𝑨𝑩)𝑪) _ {iq} = \sum _ {\ell=1}^{s}(\sum _ {m=1}^{r} a _ {im}b _ {m\ell})c _ {\ell q} = \sum _ {m=1}^{r} a _ {im}(\sum _ {\ell=1}^{s} b _ {m\ell}c _ {\ell q}) = (𝑨(𝑩𝑪)) _ {iq}$ for $𝑪 \in ℝ^{s \times p}$ (`Matrix.mul_assoc`), left/right distributivity (`Matrix.mul_add`, `Matrix.add_mul`), and reverse-order transposition $((𝑨𝑩)^{\prime}) _ {ji} = \sum _ {m=1}^{r} b _ {mj}a _ {im} = (𝑩^{\prime}𝑨^{\prime}) _ {ji}$ (`Matrix.transpose_mul`), whereas matrix multiplication is non-commutative in general even when $k = r = s \ge 2$. Furthermore, the rank of $𝑨𝑩$ satisfies **Sylvester's rank inequality** $\mathop{\mathrm{rank}}\nolimits(𝑨) + \mathop{\mathrm{rank}}\nolimits(𝑩) - r \le \mathop{\mathrm{rank}}\nolimits(𝑨𝑩) \le \min(\mathop{\mathrm{rank}}\nolimits(𝑨), \mathop{\mathrm{rank}}\nolimits(𝑩))$ (Horn and Johnson (2012, Section 0.4.5), by applying Rank–Nullity to $𝑨\vert _ {\mathop{\mathrm{col}}\nolimits(𝑩)}$), and both the spectral norm $\Vert 𝑨\Vert _ {2} := \sup _ {\Vert 𝒙\Vert _ {2}=1} \Vert{𝑨𝒙}\Vert _ {2} = (\lambda _ {\max}(𝑨^{\prime}𝑨))^{1/2}$ (`hansen_2022_econometrics :: Definition (A.23 spectral norm)`) and the Frobenius norm $\Vert 𝑨\Vert _ {F} := (\sum _ {i=1}^{k}\sum _ {m=1}^{r} a _ {im}^{2})^{1/2}$ (`hansen_2022_econometrics :: Definition (A.23 Frobenius norm)`) are sub-multiplicative: $\Vert{𝑨𝑩}\Vert _ {2} \le \Vert 𝑨\Vert _ {2}\Vert 𝑩\Vert _ {2}$ and $\Vert{𝑨𝑩}\Vert _ {F} \le \Vert 𝑨\Vert _ {F}\Vert 𝑩\Vert _ {F}$ (Horn and Johnson (2012, Theorem 5.6.2), Horn and Johnson (2012, Example 5.6.6), and `hansen_2022_econometrics :: Result (Schwarz Matrix Inequality B.15)`), with $\Vert 𝑨\Vert _ {2} \le \Vert 𝑨\Vert _ {F} \le \sqrt{\min(k, r)}\Vert 𝑨\Vert _ {2}$ (`hansen_2022_econometrics :: Result (A.23 equivalence of spectral and Frobenius norms)`).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 429-438; manuscript p. 380.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.11 trace)

**Depends on:** Definition A.5, Definition (A.11 square matrix)

**Statement.**
The **trace** of a $k \times k$ square matrix $𝑨$ is the sum of its diagonal elements

$$
    \mathop{\mathrm{tr}}\nolimits(𝑨)=\sum _ {i=1}^{k} a _ {i i} .
$$

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 440-444; manuscript p. 380.

---

### Result (A.11 cyclic property of trace)

**Depends on:** Definition (A.11 conformable matrices and matrix product), Definition (A.11 trace)

**Regime.** deterministic; conformable matrices A (k x r) and B (r x k)

**Delivers.** cyclic trace identity tr(AB) = tr(BA)

**Statement.**
A useful property is

$$
    \mathop{\mathrm{tr}}\nolimits(𝑨𝑩)=\mathop{\mathrm{tr}}\nolimits(𝑩 𝑨) .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of trace cyclicity): Neither $𝑨$ nor $𝑩$ need be square: it suffices that $𝑨 \in ℝ^{k \times r}$ and $𝑩 \in ℝ^{r \times k}$ ($k, r \ge 1$), so that $𝑨𝑩 \in ℝ^{k \times k}$ and $𝑩𝑨 \in ℝ^{r \times r}$ are square (`Matrix.trace_mul_comm` in `Mathlib`; Horn and Johnson (2012, Section 0.2.4), Magnus and Neudecker (2019, Section 1.7), and companion `hansen_2022_econometrics :: Result (A.5 trace of a matrix product)`). *Proof*: By `Definition (A.11 conformable matrices and matrix product)` and `Definition (A.11 trace)`, $(𝑨𝑩) _ {ii} = \sum _ {j=1}^{r} a _ {ij}b _ {ji}$ ($1 \le i \le k$) and $(𝑩𝑨) _ {jj} = \sum _ {i=1}^{k} b _ {ji}a _ {ij}$ ($1 \le j \le r$); interchanging the two finite sums gives $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩) = \sum _ {i=1}^{k}\sum _ {j=1}^{r} a _ {ij}b _ {ji} = \sum _ {j=1}^{r}\sum _ {i=1}^{k} b _ {ji}a _ {ij} = \mathop{\mathrm{tr}}\nolimits(𝑩𝑨)$. The trace is also linear ($\mathop{\mathrm{tr}}\nolimits(c𝑿 + d𝒀) = c\mathop{\mathrm{tr}}\nolimits(𝑿) + d\mathop{\mathrm{tr}}\nolimits(𝒀)$ for $𝑿, 𝒀 \in ℝ^{k \times k}$), transpose-invariant ($\mathop{\mathrm{tr}}\nolimits(𝑿^{\prime}) = \mathop{\mathrm{tr}}\nolimits(𝑿)$; `hansen_2022_econometrics :: Definition (A.5 trace)`), satisfies $\mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨) = \sum _ {i=1}^{k}\sum _ {j=1}^{r} a _ {ij}^{2} = \Vert 𝑨\Vert _ {F}^{2}$, and is invariant under cyclic permutations $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩𝑪) = \mathop{\mathrm{tr}}\nolimits(𝑨(𝑩𝑪)) = \mathop{\mathrm{tr}}\nolimits((𝑩𝑪)𝑨) = \mathop{\mathrm{tr}}\nolimits(𝑩𝑪𝑨) = \mathop{\mathrm{tr}}\nolimits(𝑪𝑨𝑩)$ for conformable products, whereas non-cyclic permutations fail in general ($𝑨 = \bigl[\substack{0\cr 0}\mkern4mu \substack{1\cr 0}\bigr], 𝑩 = \bigl[\substack{0\cr 1}\mkern4mu \substack{0\cr 0}\bigr], 𝑪 = \bigl[\substack{1\cr 0}\mkern4mu \substack{0\cr 0}\bigr]$ give $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩𝑪) = 1 \ne 0 = \mathop{\mathrm{tr}}\nolimits(𝑨𝑪𝑩){}$).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 446-450; manuscript p. 380.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/MatrixAlgebra.lean#L33-L39)

---

### Definition (A.11 nonsingular matrix)

**Depends on:** Definition (A.11 vector), Definition (A.11 square matrix), Definition (A.11 conformable matrices and matrix product)

**Statement.**
A square $k \times k$ matrix $𝑨$ is said to be **nonsingular** if there is no $k \times 1$ $𝒄 \neq 0$ such that $𝑨 𝒄=0$.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 452-452; manuscript p. 380.

---

### Definition (A.11 matrix inverse)

**Depends on:** Definition (A.11 identity matrix), Definition (A.11 conformable matrices and matrix product), Definition (A.11 nonsingular matrix)

**Statement.**
If a square $k \times k$ matrix $𝑨$ is nonsingular then there exists a unique $k \times k$ matrix $𝑨^{-1}$ called the **inverse** of $𝑨$ which satisfies

$$
    𝑨 𝑨^{-1}=𝑨^{-1} 𝑨=𝑰 _ {k} .
$$

**Note (addendum).** Mathematical completion: Existence and uniqueness of a two-sided inverse from trivial kernel ($\ker(𝑨) = \lbrace 𝟎\rbrace$ in `Definition (A.11 nonsingular matrix)`, equivalently $\mathop{\mathrm{rank}}\nolimits(𝑨) = k$; `Matrix.inv` with `Matrix.mul_nonsing_inv` and `Matrix.nonsing_inv_mul` in `Mathlib`, Horn and Johnson (2012, Section 0.5), and companion `hansen_2022_econometrics :: Definition (A.6 matrix rank nonsingularity and inverse)`) is a finite-dimensional theorem (on infinite-dimensional $\ell^{2}(ℕ)$, the right shift has trivial kernel without being surjective): because $𝒙 \mapsto {𝑨𝒙}$ is linear from $ℝ^{k}$ to $ℝ^{k}$ with $\dim \ker(𝑨) = 0$, the Rank–Nullity Theorem gives $\dim \mathop{\mathrm{im}}\nolimits(𝑨) = k - 0 = k$, so $𝒙 \mapsto {𝑨𝒙}$ is surjective; solving $𝑨𝒃 _ {j} = 𝒆 _ {j}$ for the $k$ standard basis vectors and setting $𝑩 := [𝒃 _ {1} \cdots 𝒃 _ {k}] \in ℝ^{k \times k}$ yields $𝑨𝑩 = 𝑰 _ {k}$. Then $𝑨(𝑩𝑨 - 𝑰 _ {k}) = (𝑨𝑩)𝑨 - 𝑨 = 𝟎$, and $\ker(𝑨) = \lbrace 𝟎\rbrace$ column-by-column forces $𝑩𝑨 = 𝑰 _ {k}$; if $\widetilde{𝑩}𝑨 = 𝑰 _ {k}$ as well, then $\widetilde{𝑩} = \widetilde{𝑩}(𝑨𝑩) = (\widetilde{𝑩}𝑨)𝑩 = 𝑩$, proving uniqueness of $𝑨^{-1} := 𝑩$. For a ${2 \times 2}$ block matrix $𝑴 = \bigl[\substack{𝑨 _ {11}\cr 𝑨 _ {21}}\mkern4mu \substack{𝑨 _ {12}\cr 𝑨 _ {22}}\bigr]$ with nonsingular pivot $𝑨 _ {11}$ and nonsingular Schur complement $𝑺 := 𝑨 _ {22} - 𝑨 _ {21}𝑨 _ {11}^{-1}𝑨 _ {12}$, direct block multiplication verifies the **partitioned inverse** $𝑴^{-1} = \bigl[\substack{𝑨 _ {11}^{-1} + 𝑨 _ {11}^{-1}𝑨 _ {12}𝑺^{-1}𝑨 _ {21}𝑨 _ {11}^{-1}\cr -𝑺^{-1}𝑨 _ {21}𝑨 _ {11}^{-1}}\mkern4mu \substack{-𝑨 _ {11}^{-1}𝑨 _ {12}𝑺^{-1}\cr 𝑺^{-1}}\bigr]$ (Horn and Johnson (2012, Section 0.7.3); `hansen_2022_econometrics :: Result (A.6 partitioned matrix inverse)`, used in conditional normal distributions `Theorem 5.14`) and the **Sherman–Morrison–Woodbury identity** $(𝑨 + 𝑼𝑪𝑽^{\prime})^{-1} = 𝑨^{-1} - 𝑨^{-1}𝑼(𝑪^{-1} + 𝑽^{\prime}𝑨^{-1}𝑼)^{-1}𝑽^{\prime}𝑨^{-1}$ whenever $𝑨 \in ℝ^{k \times k}$, $𝑪 \in ℝ^{m \times m}$, and $𝑪^{-1} + 𝑽^{\prime}𝑨^{-1}𝑼 \in ℝ^{m \times m}$ are nonsingular (Horn and Johnson (2012, Section 0.7.4); `hansen_2022_econometrics :: Result (A.6 Woodbury matrix identity)` and `hansen_2022_econometrics :: Result (A.6 Sherman-Morrison formula)`).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 454-458; manuscript p. 380.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.11 matrix inverse properties)

**Depends on:** Definition (A.11 transpose), Definition (A.11 conformable matrices and matrix product), Definition (A.11 nonsingular matrix), Definition (A.11 matrix inverse)

**Regime.** deterministic; non-singular k x k matrices A and C

**Delivers.** transpose-inverse commutation and reverse-order product inverse identities

**Statement.**
For non-singular $𝑨$ and $𝑪$, some useful properties include

$$
    \begin{aligned}
    \left(𝑨^{-1}\right)^{\prime} & =\left(𝑨^{\prime}\right)^{-1} \cr
    (𝑨𝑪)^{-1} & =𝑪^{-1} 𝑨^{-1} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of matrix inverse properties): Assume $𝑨, 𝑪 \in ℝ^{k \times k}$ are nonsingular square matrices of the same dimension $k \ge 1$ (`Matrix.transpose_nonsing_inv` and `Matrix.mul_inv_rev` in `Mathlib`; Horn and Johnson (2012, Section 0.5) and companion `hansen_2022_econometrics :: Result (A.6 basic properties of matrix inverses)`). *Proof* via uniqueness of the inverse (`Definition (A.11 matrix inverse)`) and associativity/transposition (`Definition (A.11 conformable matrices and matrix product)`): (1) Transposing $𝑨𝑨^{-1} = 𝑰 _ {k} = 𝑨^{-1}𝑨$ gives $(𝑨^{-1})^{\prime}𝑨^{\prime} = 𝑰 _ {k}^{\prime} = 𝑰 _ {k} = 𝑨^{\prime}(𝑨^{-1})^{\prime}$; hence $𝑨^{\prime}𝒄 = 𝟎 \implies 𝒄 = (𝑨^{-1})^{\prime}𝑨^{\prime}𝒄 = 𝟎$, so $𝑨^{\prime}$ is nonsingular (`Definition (A.11 nonsingular matrix)`) with unique inverse $(𝑨^{\prime})^{-1} = (𝑨^{-1})^{\prime}$ (in particular, if $𝑨 = 𝑨^{\prime}$ is symmetric, then $𝑨^{-1}$ is symmetric). (2) Associativity gives $(𝑨𝑪)(𝑪^{-1}𝑨^{-1}) = 𝑨(𝑪𝑪^{-1})𝑨^{-1} = 𝑰 _ {k}$ and $(𝑪^{-1}𝑨^{-1})(𝑨𝑪) = 𝑪^{-1}(𝑨^{-1}𝑨)𝑪 = 𝑰 _ {k}$; hence $𝑨𝑪𝒙 = 𝟎 \implies 𝒙 = 𝑪^{-1}𝑨^{-1}𝑨𝑪𝒙 = 𝟎$, so $𝑨𝑪$ is nonsingular with unique inverse $(𝑨𝑪)^{-1} = 𝑪^{-1}𝑨^{-1}$.

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 460-467; manuscript p. 380.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/MatrixAlgebra.lean#L41-L47)

---

### Definition (A.11 positive semi-definite matrix)

**Depends on:** Definition (A.11 vector), Definition (A.11 transpose), Definition (A.11 symmetric matrix), Definition (A.11 conformable matrices and matrix product)

**Statement.**
A $k \times k$ real symmetric square matrix $𝑨$ is **positive semi-definite** if for all $𝒄 \neq 0, 𝒄^{\prime} 𝑨 𝒄 \geq 0$. This is written as $𝑨 \geq 0$.

**Note (addendum).** Mathematical completion: Symmetry $𝑨 = 𝑨^{\prime}$ (`Definition (A.11 symmetric matrix)`) is an essential component of this definition (`Matrix.PosSemidef` in `Mathlib` likewise bundles Hermitian symmetry; companion `hansen_2022_econometrics :: Definition (A.10 positive semi-definite and positive definite matrices)`): for an asymmetric matrix $𝑴 \in ℝ^{k \times k}$, $𝒄^{\prime}𝑴𝒄 = (𝒄^{\prime}𝑴𝒄)^{\prime} = 𝒄^{\prime}𝑴^{\prime}𝒄 = \frac{1}{2}𝒄^{\prime}(𝑴 + 𝑴^{\prime})𝒄$ ignores the skew-symmetric part $\frac{1}{2}(𝑴 - 𝑴^{\prime})$ (for instance, $𝑴 = \bigl[\substack{1\cr -1}\mkern4mu \substack{1\cr 1}\bigr]$ satisfies $𝒄^{\prime}𝑴𝒄 = \Vert 𝒄\Vert^{2} \gt 0$ for all $𝒄 \ne 𝟎$ yet has non-real eigenvalues $1 \pm \mathrm{i}$ and fails orthogonal diagonalizability). Note also that $𝒄^{\prime}𝑨𝒄 \ge 0$ for all $𝒄 \ne 𝟎$ is equivalent to $𝒄^{\prime}𝑨𝒄 \ge 0$ for all $𝒄 \in ℝ^{k}$ since $𝟎^{\prime}𝑨𝟎 = 0$, and that for symmetric $𝑨 \ge 0$ one has $𝒄^{\prime}𝑨𝒄 = 0 \iff {𝑨𝒄} = 𝟎$ (Horn and Johnson (2012, Observation 7.1.6): $0 \le (t𝒄 + 𝑨𝒄)^{\prime}𝑨(t𝒄 + 𝑨𝒄) = 2t\Vert{𝑨𝒄}\Vert^{2} + 𝒄^{\prime}𝑨^{3}𝒄$ for all $t \in ℝ$ forces $\Vert{𝑨𝒄}\Vert = 0$; compare covariance matrices $\boldsymbol{\Sigma} = 𝔼[(𝑿 - \boldsymbol{\mu})(𝑿 - \boldsymbol{\mu})^{\prime}] \ge 0$ in `Theorem 4.21`).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 469-469; manuscript p. 381.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.11 positive definite matrix and matrix ordering)

**Depends on:** Definition (A.11 matrix sum and scalar multiplication), Definition (A.11 positive semi-definite matrix)

**Statement.**
A $k \times k$ real symmetric square matrix $𝑨$ is **positive definite** if for all $𝒄 \neq 0, 𝒄^{\prime} 𝑨 𝒄\gt0$. This is written as $𝑨\gt0$.
If $𝑨$ and $𝑩$ are each $k \times k$, we write $𝑨 \geq 𝑩$ if $𝑨-𝑩 \geq 0$. This means that the difference between $𝑨$ and $𝑩$ is positive semi-definite. Similarly we write $𝑨\gt 𝑩$ if $𝑨-𝑩\gt0$.

**Note (addendum).** Mathematical completion: Writing $𝑨 \ge 𝑩$ or $𝑨 \gt 𝑩$ requires both $𝑨$ and $𝑩$ to be $k \times k$ *real symmetric* matrices so that $𝑨 - 𝑩$ is symmetric as required by `Definition (A.11 positive semi-definite matrix)` (`Matrix.PosDef` in `Mathlib`; Horn and Johnson (2012, Definition 7.7.1) and companion `hansen_2022_econometrics :: Definition (A.10 positive semi-definite and positive definite matrices)`). On the space of $k \times k$ real symmetric matrices, $\ge$ is the **Loewner partial order**: it is reflexive ($𝑨 - 𝑨 = 𝟎 \ge 0$), antisymmetric (if $𝑨 \ge 𝑩$ and $𝑩 \ge 𝑨$, then $𝒄^{\prime}(𝑨 - 𝑩)𝒄 = 0$ for all $𝒄 \in ℝ^{k}$, so $0 = (𝒖 + 𝒗)^{\prime}(𝑨 - 𝑩)(𝒖 + 𝒗) = 2𝒖^{\prime}(𝑨 - 𝑩)𝒗$ for all $𝒖, 𝒗 \in ℝ^{k}$, forcing $𝑨 = 𝑩$), and transitive ($𝒄^{\prime}(𝑨 - 𝑪)𝒄 = 𝒄^{\prime}(𝑨 - 𝑩)𝒄 + 𝒄^{\prime}(𝑩 - 𝑪)𝒄 \ge 0$), but is *not* a total order whenever $k \ge 2$ (e.g., $\mathop{\mathrm{diag}}\nolimits(1, 0)$ and $\mathop{\mathrm{diag}}\nolimits(0, 1)$ are incomparable since $\mathop{\mathrm{diag}}\nolimits(1, -1)$ is indefinite). By Rayleigh–Ritz (Horn and Johnson (2012, Theorem 4.2.2); `hansen_2022_econometrics :: Result (Quadratic Inequality B.18)`), any symmetric $𝑨$ satisfies $\lambda _ {\min}(𝑨)\Vert 𝒄\Vert^{2} \le 𝒄^{\prime}𝑨𝒄 \le \lambda _ {\max}(𝑨)\Vert 𝒄\Vert^{2}$, and for symmetric $𝑨 \ge 𝑩 \gt 0$, inversion reverses the Loewner order to $𝑩^{-1} \ge 𝑨^{-1} \gt 0$ (Horn and Johnson (2012, Corollary 7.7.4): congruence by $𝑩^{-1/2}$ from `Result (A.11 positive definite matrix properties)` gives $𝑴 := 𝑩^{-1/2}𝑨𝑩^{-1/2} \ge 𝑰 _ {k}$ with eigenvalues ${\ge 1}$, so $𝑴^{-1} = 𝑩^{1/2}𝑨^{-1}𝑩^{1/2} \le 𝑰 _ {k}$, and congruence by $𝑩^{-1/2}$ yields $𝑨^{-1} \le 𝑩^{-1}$).

**Note.** The paragraph immediately following cautions that $𝑨 \gt 0$ means positive definiteness rather than elementwise non-zero entries. Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 470-471; manuscript p. 381.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.11 positive definite matrix properties)

**Depends on:** Definition (A.11 transpose), Definition (A.11 conformable matrices and matrix product), Definition (A.11 nonsingular matrix), Definition (A.11 matrix inverse), Definition (A.11 positive semi-definite matrix), Definition (A.11 positive definite matrix and matrix ordering)

**Regime.** deterministic; real symmetric positive semi-definite matrix B >= 0 or positive definite matrix A > 0

**Delivers.** preservation of positive semi-definiteness under congruence G'BG, non-singularity and positive definiteness of A^{-1}, and factorization A = CC' with non-singular C

**Statement.**
Some properties include the following:

1. If $𝑨=𝑮^{\prime} 𝑩 𝑮$ with $𝑩 \geq 0$ then $𝑨 \geq 0$.
2. If $𝑨\gt0$ then $𝑨$ is non-singular, $𝑨^{-1}$ exists, and $𝑨^{-1}\gt0$.
3. If $𝑨\gt0$ then $𝑨=𝑪 𝑪^{\prime}$ where $𝑪$ is non-singular.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of positive definite matrix properties): Exact dimensions and self-contained proofs (Horn and Johnson (2012, Observation 7.1.8), Horn and Johnson (2012, Theorem 4.1.5), Horn and Johnson (2012, Theorem 7.2.6), Horn and Johnson (2012, Corollary 7.2.9), Magnus and Neudecker (2019, Theorem 1.8), Magnus and Neudecker (2019, Theorem 1.13), and companion `hansen_2022_econometrics :: Theorem A.3`, `hansen_2022_econometrics :: Theorem A.4`, `hansen_2022_econometrics :: Definition (A.13 matrix square root)`, and `hansen_2022_econometrics :: Definition (A.16 Cholesky decomposition)`): (1) Let $𝑩 \in ℝ^{m \times m}$ satisfy $𝑩 \ge 0$ and let $𝑮 \in ℝ^{m \times k}$ be arbitrary; then $𝑨 := 𝑮^{\prime}𝑩𝑮 \in ℝ^{k \times k}$ is symmetric ($𝑨^{\prime} = 𝑮^{\prime}𝑩^{\prime}𝑮 = 𝑨$) and $𝒄^{\prime}𝑨𝒄 = (𝑮𝒄)^{\prime}𝑩(𝑮𝒄) \ge 0$ for all $𝒄 \in ℝ^{k}$, so $𝑨 \ge 0$ (`Matrix.PosSemidef`; and if $𝑩 \gt 0$, then $𝑮^{\prime}𝑩𝑮 \gt 0$ if and only if $\ker(𝑮) = \lbrace 𝟎\rbrace$, i.e., $\mathop{\mathrm{rank}}\nolimits(𝑮) = k$; compare `Theorem 4.23` and `Theorem 5.10`). (2) Let $𝑨 \in ℝ^{k \times k}$ satisfy $𝑨 \gt 0$. If $𝑨𝒄 = 𝟎$ with $𝒄 \ne 𝟎$, then $0 = 𝒄^{\prime}𝑨𝒄 \gt 0$, a contradiction; hence $𝑨$ is nonsingular (`Definition (A.11 nonsingular matrix)`) and $𝑨^{-1}$ exists (`Definition (A.11 matrix inverse)`). By `Result (A.11 matrix inverse properties)`, $(𝑨^{-1})^{\prime} = (𝑨^{\prime})^{-1} = 𝑨^{-1}$, and for every $𝒅 \in ℝ^{k} \setminus \lbrace 𝟎\rbrace$, $𝒄 := 𝑨^{-1}𝒅 \ne 𝟎$ satisfies $𝒅^{\prime}𝑨^{-1}𝒅 = (𝑨𝒄)^{\prime}𝑨^{-1}(𝑨𝒄) = 𝒄^{\prime}𝑨𝒄 \gt 0$, so $𝑨^{-1} \gt 0$. (3a) *Cholesky factorization*: By induction on $k \ge 1$ there exists a unique lower-triangular $𝑪 \in ℝ^{k \times k}$ with $C _ {ii} \gt 0$ (hence nonsingular) such that $𝑨 = 𝑪𝑪^{\prime}$: for $k = 1$, $C = [\sqrt{a _ {11}}]$ ($a _ {11} = 𝒆 _ {1}^{\prime}𝑨𝒆 _ {1} \gt 0$); for $k \ge 2$, partitioning $𝑨 = \bigl[\substack{𝑨 _ {11}\cr 𝒂 _ {12}^{\prime}}\mkern4mu \substack{𝒂 _ {12}\cr a _ {kk}}\bigr]$ gives $𝑨 _ {11} \gt 0$ (so $𝑨 _ {11} = 𝑪 _ {11}𝑪 _ {11}^{\prime}$) and positive Schur complement $s := a _ {kk} - 𝒂 _ {12}^{\prime}𝑨 _ {11}^{-1}𝒂 _ {12} = (-𝒂 _ {12}^{\prime}𝑨 _ {11}^{-1}, 1)𝑨(-𝒂 _ {12}^{\prime}𝑨 _ {11}^{-1}, 1)^{\prime} \gt 0$, whence $𝑪 := \bigl[\substack{𝑪 _ {11}\cr 𝒂 _ {12}^{\prime}(𝑪 _ {11}^{\prime})^{-1}}\mkern4mu \substack{𝟎\cr \sqrt{s}}\bigr]$ is uniquely determined, nonsingular ($𝑪𝒙 = 𝟎 \implies 𝒙 = 𝟎$ by forward substitution), and satisfies $𝑪𝑪^{\prime} = 𝑨$. (3b) *Real Spectral Theorem and symmetric square root* (`Matrix.IsHermitian.spectral_theorem` in `Mathlib`): For any real symmetric $𝑨 \in ℝ^{k \times k}$, induction on $k$ yields an orthogonal matrix $𝑸 \in ℝ^{k \times k}$ ($𝑸^{\prime}𝑸 = 𝑸𝑸^{\prime} = 𝑰 _ {k}$) and real diagonal $\boldsymbol{\Lambda} = \mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, \dots, \lambda _ {k})$ with $𝑨 = 𝑸\boldsymbol{\Lambda}𝑸^{\prime}$: any root $\lambda _ {1} \in ℂ$ of $\det(\lambda 𝑰 _ {k} - 𝑨) = 0$ with $𝑨𝒛 = \lambda _ {1}𝒛$ ($𝒛 \in ℂ^{k} \setminus \lbrace 𝟎\rbrace$) satisfies $\lambda _ {1}𝒛^{\ast}𝒛 = 𝒛^{\ast}𝑨𝒛 = (𝑨𝒛)^{\ast}𝒛 = \overline{\lambda _ {1}}𝒛^{\ast}𝒛$ so $\lambda _ {1} \in ℝ$, taking real or imaginary part of $𝒛$ and normalizing gives $𝒒 _ {1} \in ℝ^{k}$ ($\Vert 𝒒 _ {1}\Vert = 1, 𝑨𝒒 _ {1} = \lambda _ {1}𝒒 _ {1}$), extending $𝒒 _ {1}$ via Gram–Schmidt to $[𝒒 _ {1}\mkern5mu 𝑸 _ {2}]$ ($𝑸 _ {2}^{\prime}𝒒 _ {1} = 𝟎, 𝑸 _ {2}^{\prime}𝑸 _ {2} = 𝑰 _ {k-1}$) block-diagonalizes $[𝒒 _ {1}\mkern5mu 𝑸 _ {2}]^{\prime}𝑨[𝒒 _ {1}\mkern5mu 𝑸 _ {2}] = \mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, 𝑸 _ {2}^{\prime}𝑨𝑸 _ {2})$, and applying the induction hypothesis to symmetric $𝑸 _ {2}^{\prime}𝑨𝑸 _ {2} \in ℝ^{(k-1)\times(k-1)}$ completes the decomposition. Consequently, symmetric $𝑨 \ge 0 \iff$ all $\lambda _ {j} \ge 0$, $𝑨 \gt 0 \iff$ all $\lambda _ {j} \gt 0$, symmetric idempotents $𝑷 = 𝑷^{\prime} = 𝑷^{2}$ have $\lambda _ {j} \in \lbrace0, 1\rbrace$ and $\mathop{\mathrm{rank}}\nolimits(𝑷) = \mathop{\mathrm{tr}}\nolimits(𝑷)$ (`hansen_2022_econometrics :: Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)`), and for $𝑨 \gt 0$ setting $𝑪 = 𝑨^{1/2} := 𝑸\mathop{\mathrm{diag}}\nolimits(\sqrt{\lambda _ {1}}, \dots, \sqrt{\lambda _ {k}})𝑸^{\prime} \gt 0$ gives the unique symmetric positive-definite square root satisfying $(𝑨^{1/2})^{2} = 𝑨$ (unique because any $𝑺 \gt 0$ with $𝑺^{2} = 𝑨$ maps each $\mu$-eigenvector of $𝑺$, ${\mu \gt 0}$, into the $\mu^{2}$-eigenspace of $𝑨$, forcing $\mu = \sqrt{\lambda _ {j}}$ on each eigenspace).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 475-479; manuscript p. 381.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/MatrixAlgebra.lean#L101-L112)

---

### Definition (A.11 determinant)

**Depends on:** Definition (A.11 scalar), Definition (A.11 vector), Definition (A.11 square matrix), Definition (A.11 conformable matrices and matrix product)

**Statement.**
The **determinant**, written $\mathop{\mathrm{det}}\nolimits 𝑨$ or $\vert 𝑨\vert$, of a square matrix $𝑨$ is a scalar measure of the transformation $𝑨𝒙$. The precise definition is technical. See Appendix A of *Econometrics* for details.

**Note (addendum).** Mathematical completion: Explicitly, for $𝑨 = (a _ {ij}) \in ℝ^{k \times k}$, the determinant (`Matrix.det_apply` in `Mathlib`; Horn and Johnson (2012, Section 0.3), Magnus and Neudecker (2019, Section 1.9), and companion `hansen_2022_econometrics :: Definition (A.8 determinant)`) is defined by the **Leibniz permutation formula** $\det 𝑨 := \sum _ {\sigma \in S _ {k}} \mathop{\mathrm{sgn}}\nolimits(\sigma)\prod _ {i=1}^{k} a _ {i,\sigma(i)}$, where $S _ {k}$ is the symmetric group of permutations of $\lbrace1, \dots, k\rbrace$ and $\mathop{\mathrm{sgn}}\nolimits(\sigma) \in \lbrace+1, -1\rbrace$ is the parity signature; equivalently, $\det : ℝ^{k \times k} \to ℝ$ is the unique function that is multilinear and alternating in the columns (or rows) of $𝑨$ with $\det 𝑰 _ {k} = 1$, and satisfies **Laplace's cofactor expansion** $\det 𝑨 = \sum _ {j=1}^{k} a _ {ij}C _ {ij}$ along any row $i$, where $C _ {ij} := (-1)^{i+j}\det 𝑨 _ {-i,-j}$ (`hansen_2022_econometrics :: Definition (A.8 minor cofactor and Laplace expansion)`). From this definition follow $\det 𝑨^{\prime} = \det 𝑨$ (reindexing $\sigma \mapsto \sigma^{-1}$ with $\mathop{\mathrm{sgn}}\nolimits(\sigma^{-1}) = \mathop{\mathrm{sgn}}\nolimits(\sigma){}$), the triangular product formula $\det 𝑨 = \prod _ {i=1}^{k} a _ {ii}$ (only $\sigma = \mathrm{id}$ avoids a zero entry), multiplicativity $\det(𝑨𝑩) = (\det 𝑨)(\det 𝑩)$ (`hansen_2022_econometrics :: Theorem A.1`), Lebesgue volume scaling $\mathop{\mathrm{vol}}\nolimits _ {k}(𝑨(E)) = \vert\det 𝑨\vert\thinspace\mathop{\mathrm{vol}}\nolimits _ {k}(E)$ for measurable $E \subseteq ℝ^{k}$ (normalizing the multivariate normal density in `Theorem 4.27` and `Theorem 5.12`; Davidson (1994, Theorem 8.18)), and **Jacobi's derivative formula** $\frac{\partial}{\partial 𝑨}\log\vert\det 𝑨\vert = (\det 𝑨)^{-1}(C _ {ij}) = (𝑨^{\prime})^{-1}$ for unconstrained $𝑨$ on the open set $\lbrace\det 𝑨 \ne 0\rbrace$ (`hansen_2022_econometrics :: Theorem A.6`; Magnus and Neudecker (2019, Theorem 8.2), noting that if $𝑨 = 𝑨^{\prime}$ is constrained to be symmetric with free coordinates $a _ {i j}$ for $i \le j$, chain-rule differentiation doubles off-diagonal partials to $2(𝑨^{-1}) _ {i j}$ for $i \lt j$ while diagonal partials remain $(𝑨^{-1}) _ {i i}$; Magnus and Neudecker (2019, Section 15.4)).

**Note.** The text states that the precise definition is technical and refers to Appendix A of the companion volume *Econometrics* for details. Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 481-481; manuscript p. 381.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Result (A.11 determinant properties)

**Depends on:** Definition (A.11 square matrix), Definition (A.11 nonsingular matrix), Definition (A.11 matrix inverse), Definition (A.11 determinant)

**Regime.** deterministic; square matrix A (non-singular in Item 2)

**Delivers.** singularity characterization det A = 0 and inverse determinant identity det A^{-1} = 1 / det A

**Statement.**
Useful properties are:

1. $\mathop{\mathrm{det}}\nolimits 𝑨=0$ if and only if $𝑨$ is singular.
2. $\mathop{\mathrm{det}}\nolimits 𝑨^{-1}=\frac{1}{\mathop{\mathrm{det}}\nolimits 𝑨}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of determinant properties): In item 1, $𝑨 \in ℝ^{k \times k}$ is any square matrix (\"singular\" means not nonsingular in `Definition (A.11 nonsingular matrix)`, i.e., $\exists 𝒄 \in ℝ^{k} \setminus \lbrace 𝟎\rbrace$ with $𝑨𝒄 = 𝟎$); item 2 implicitly requires $𝑨 \in ℝ^{k \times k}$ to be nonsingular so $𝑨^{-1}$ exists and $\det 𝑨 \ne 0$ (`Matrix.det_mul`, `Matrix.isUnit_iff_isUnit_det`, and `Matrix.det_nonsing_inv` in `Mathlib`; Horn and Johnson (2012, Section 0.3) and companion `hansen_2022_econometrics :: Theorem A.1`). *Self-contained proofs* from `Definition (A.11 determinant)`: First establish multiplicativity $\det(𝑨𝑩) = (\det 𝑨)(\det 𝑩)$ for $𝑨, 𝑩 \in ℝ^{k \times k}$: writing column $j$ of $𝑨𝑩$ as $𝑨𝒃 _ {j} = \sum _ {\ell _ {j}=1}^{k} b _ {\ell _ {j},j}𝒂 _ {\ell _ {j}}$ and expanding by column multilinearity gives $\det[𝑨𝒃 _ {1}, \dots, 𝑨𝒃 _ {k}] = \sum _ {\ell _ {1}, \dots, \ell _ {k}=1}^{k}(\prod _ {j=1}^{k} b _ {\ell _ {j},j})\det[𝒂 _ {\ell _ {1}}, \dots, 𝒂 _ {\ell _ {k}}]$; by alternatingness every tuple with a repeated index vanishes, leaving permutations $\sigma : j \mapsto \ell _ {j}$ in $S _ {k}$ for which $\det[𝒂 _ {\sigma(1)}, \dots, 𝒂 _ {\sigma(k)}] = \mathop{\mathrm{sgn}}\nolimits(\sigma)\det 𝑨$, so $\det(𝑨𝑩) = (\det 𝑨)\sum _ {\sigma \in S _ {k}} \mathop{\mathrm{sgn}}\nolimits(\sigma)\prod _ {j=1}^{k} b _ {\sigma(j),j} = (\det 𝑨)(\det 𝑩^{\prime}) = (\det 𝑨)(\det 𝑩)$. (1) If $𝑨$ is singular, $\sum _ {j=1}^{k} c _ {j}𝒂 _ {j} = 𝟎$ with some $c _ {m} \ne 0$; substituting $𝒂 _ {m} = -\sum _ {j \ne m}(c _ {j}/c _ {m})𝒂 _ {j}$ into column $m$ expands into determinants with repeated columns, each equal to ${0}$, so $\det 𝑨 = 0$. Conversely, if $𝑨$ is nonsingular, $𝑨^{-1}$ exists (`Definition (A.11 matrix inverse)`) and multiplicativity on $𝑨𝑨^{-1} = 𝑰 _ {k}$ gives $(\det 𝑨)(\det 𝑨^{-1}) = \det 𝑰 _ {k} = 1$, forcing $\det 𝑨 \ne 0$. (2) Dividing $(\det 𝑨)(\det 𝑨^{-1}) = 1$ by $\det 𝑨 \ne 0$ immediately gives $\det 𝑨^{-1} = 1/\det 𝑨$. Furthermore, for a ${2 \times 2}$ block matrix $𝑴 = \bigl[\substack{𝑨 _ {11}\cr 𝑨 _ {21}}\mkern4mu \substack{𝑨 _ {12}\cr 𝑨 _ {22}}\bigr]$ with nonsingular pivot $𝑨 _ {11}$, factoring $𝑴 = \bigl[\substack{𝑰\cr 𝑨 _ {21}𝑨 _ {11}^{-1}}\mkern4mu \substack{𝟎\cr 𝑰}\bigr]\bigl[\substack{𝑨 _ {11}\cr 𝟎}\mkern4mu \substack{𝑨 _ {12}\cr 𝑨 _ {22} - 𝑨 _ {21}𝑨 _ {11}^{-1}𝑨 _ {12}}\bigr]$ and applying multiplicativity and block-triangularity (`Matrix.det_fromBlocks_one₁₁`; Horn and Johnson (2012, Section 0.8.5)) yields the **Schur block-determinant identity** $\det 𝑴 = (\det 𝑨 _ {11})\det(𝑨 _ {22} - 𝑨 _ {21}𝑨 _ {11}^{-1}𝑨 _ {12})$ (and at $𝑴 = \bigl[\substack{𝑰 _ {k}\cr 𝑽^{\prime}}\mkern4mu \substack{-𝑼\cr 𝑰 _ {r}}\bigr]$ yields Sylvester's determinant identity $\det(𝑰 _ {k} + 𝑼𝑽^{\prime}) = \det(𝑰 _ {r} + 𝑽^{\prime}𝑼){}$).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 482-485; manuscript p. 381.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/MatrixAlgebra.lean#L132-L138)

---

[Previous part](part_03.md) · End of [`appendix_a`](../appendix_a.md)
