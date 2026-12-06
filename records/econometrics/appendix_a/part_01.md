[Econometrics: records](../README.md) / [`appendix_a`](../appendix_a.md) / part 1 of 6

### Definition (A.1 scalars vectors and matrices)

**Depends on:** none

**Statement.**
A **scalar** $a$ is a single number.

A **vector** $𝒂$ is a $k \times 1$ list of numbers typically arranged in a column. We write this as

$$
    𝒂=\left(\begin{array}{c}
    a _ {1} \cr
    a _ {2} \cr
    \vdots \cr
    a _ {k}
    \end{array}\right) .
$$

Equivalently, a vector $𝒂$ is an element of Euclidean $k$ space, written as $𝒂 \in ℝ^{k}$. If $k=1$ then $𝒂$ is a scalar.

A **matrix** $𝑨$ is a $k \times r$ rectangular array of numbers, written as

$$
    𝑨=\left[\begin{array}{cccc}
    a _ {11} & a _ {12} & \cdots & a _ {1 r} \cr
    a _ {21} & a _ {22} & \cdots & a _ {2 r} \cr
    \vdots & \vdots & & \vdots \cr
    a _ {k 1} & a _ {k 2} & \cdots & a _ {k r}
    \end{array}\right] .
$$

By convention $a _ {i j}$ refers to the element in the $i^{t h}$ row and $j^{t h}$ column of $𝑨$. If $r=1$ then $𝑨$ is a column vector. If $k=1$ then $𝑨$ is a row vector. If $r=k=1$, then $𝑨$ is a scalar.

A standard convention (which we will follow in this text whenever possible) is to denote scalars by lower-case italics $a$, vectors by lower-case bold italics $𝒂$, and matrices by upper-case bold italics $𝑨$. Sometimes a matrix $𝑨$ is denoted by the symbol $\left(a _ {i j}\right)$.

A matrix can be written as a set of column vectors or as a set of row vectors. That is,

$$
    𝑨=\left[\begin{array}{llll}
    𝒂 _ {1} & 𝒂 _ {2} & \cdots & 𝒂 _ {r}
    \end{array}\right]=\left[\begin{array}{c}
    \boldsymbol{\alpha} _ {1} \cr
    \boldsymbol{\alpha} _ {2} \cr
    \vdots \cr
    \boldsymbol{\alpha} _ {k}
    \end{array}\right]
$$

where

$$
    𝒂 _ {i}=\left[\begin{array}{c}
    a _ {1 i} \cr
    a _ {2 i} \cr
    \vdots \cr
    a _ {k i}
    \end{array}\right]
$$

are column vectors and

$$
    \boldsymbol{\alpha} _ {j}=\left[\begin{array}{llll}
    a _ {j 1} & a _ {j 2} & \cdots & a _ {j r}
    \end{array}\right]
$$

are row vectors.

**Note.** Section A.1 Notation. Source passage: Appendix_A/Appendix_A.md, lines 7-69; manuscript p. 958-959.

---

### Definition (A.1 matrix transpose)

**Depends on:** Definition (A.1 scalars vectors and matrices)

**Statement.**
The **transpose** of a matrix $𝑨$, denoted $𝑨^{\prime}, 𝑨^{\top}$, or $𝑨^{t}$, is obtained by flipping the matrix on its diagonal. In most of the econometrics literature, and this textbook, we use $𝑨^{\prime}$, but in the mathematics literature $𝑨^{\top}$ is the convention. Thus

$$
    𝑨^{\prime}=\left[\begin{array}{cccc}
    a _ {11} & a _ {21} & \cdots & a _ {k 1} \cr
    a _ {12} & a _ {22} & \cdots & a _ {k 2} \cr
    \vdots & \vdots & & \vdots \cr
    a _ {1 r} & a _ {2 r} & \cdots & a _ {k r}
    \end{array}\right] .
$$

Alternatively, letting $𝑩=𝑨^{\prime}$, then $b _ {i j}=a _ {j i}$. Note that if $𝑨$ is $k \times r$, then $𝑨^{\prime}$ is $r \times k$. If $𝒂$ is a $k \times 1$ vector, then $𝒂^{\prime}$ is a $1 \times k$ row vector.

**Note.** Section A.1 Notation. Source passage: Appendix_A/Appendix_A.md, lines 71-82; manuscript p. 959.

---

### Definition (A.1 square symmetric diagonal and triangular matrices)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.1 matrix transpose)

**Statement.**
A matrix is **square** if $k=r$. A square matrix is **symmetric** if $𝑨=𝑨^{\prime}$, which requires $a _ {i j}=a _ {j i}$. A square matrix is **diagonal** if the off-diagonal elements are all zero, so that $a _ {i j}=0$ if $i \neq j$. A square matrix is **upper (lower) diagonal** if all elements below (above) the diagonal equal zero.

**Note (addendum).** Mathematical completion: For $𝑨 = (a _ {ij}) \in ℝ^{k \times k}$ (`Matrix (Fin k) (Fin k) ℝ` in `Mathlib`), symmetry $𝑨 = 𝑨^{\prime}$ requires $a _ {i j} = a _ {j i}$ for all $1 \le i, j \le k$ (`Matrix.IsSymm`). What the text calls 'upper (lower) diagonal' is standardly termed **upper (lower) triangular** (matching `Theorem A.1` item 10 and Sections A.13, A.16, and A.17): $𝑨$ is upper triangular if $a _ {i j} = 0$ whenever $i \gt j$ (`Matrix.BlockTriangular`), lower triangular if $a _ {i j} = 0$ whenever $i \lt j$, and diagonal if and only if $𝑨$ is simultaneously upper and lower triangular ($a _ {i j} = 0$ for all $i \ne j$).

**Note.** Section A.1 Notation. Source passage: Appendix_A/Appendix_A.md, lines 84-84; manuscript p. 959.

---

### Definition (A.1 identity matrix)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices)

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

**Note.** Section A.1 Notation. Source passage: Appendix_A/Appendix_A.md, lines 86-95; manuscript p. 959.

---

### Definition (A.1 partitioned matrix)

**Depends on:** Definition (A.1 scalars vectors and matrices)

**Statement.**
A **partitioned matrix** takes the form

$$
    𝑨=\left[\begin{array}{cccc}
    𝑨 _ {11} & 𝑨 _ {12} & \cdots & 𝑨 _ {1 r} \cr
    𝑨 _ {21} & 𝑨 _ {22} & \cdots & 𝑨 _ {2 r} \cr
    \vdots & \vdots & & \vdots \cr
    𝑨 _ {k 1} & 𝑨 _ {k 2} & \cdots & 𝑨 _ {k r}
    \end{array}\right]
$$

where the $𝑨 _ {i j}$ denote matrices, vectors and/or scalars.

**Note (addendum).** Mathematical completion: Well-posedness of a $k \times r$ block-partitioned matrix $𝑨 = (𝑨 _ {ij}) _ {1 \le i \le k,\thinspace 1 \le j \le r}$ as a single rectangular matrix (`Matrix.fromBlocks` in `Mathlib`; Horn and Johnson (2012, Section 0.7.2)) requires conformal row and column block dimensions: there must exist row counts $m _ {1}, \dots, m _ {k} \ge 1$ and column counts $n _ {1}, \dots, n _ {r} \ge 1$ such that every block $𝑨 _ {i j}$ has exact dimensions $m _ {i} \times n _ {j}$, yielding total matrix dimensions $(\sum _ {i=1}^{k} m _ {i}) \times (\sum _ {j=1}^{r} n _ {j})$ and blockwise transpose $(𝑨^{\prime}) _ {ji} = 𝑨 _ {ij}^{\prime}$.

**Note.** Section A.1 Notation. Source passage: Appendix_A/Appendix_A.md, lines 97-108; manuscript p. 959.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.2 complex vectors matrices and conjugate transpose)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.1 matrix transpose)

**Statement.**
Scalars, vectors and matrices may contain real or complex numbers as entries. (However, most econometric applications exclusively use real matrices.) If all elements of a vector $𝒙$ are real we say that $𝒙$ is a real vector, and similarly for matrices.

Recall that a complex number can be written as $x=a+b \mathrm{i}$ where where $\mathrm{i}=\sqrt{-1}$ and $a$ and $b$ are real numbers. Similarly, a vector with complex elements can be written as $𝒙=𝒂+𝒃 \mathrm{i}$ where $𝒂$ and $𝒃$ are real vectors, and a matrix with complex elements can be written as $𝑿=𝑨+𝑩 \mathrm{i}$ where $𝑨$ and $𝑩$ are real matrices.

Recall that the complex conjugate of $x=a+b \mathrm{i}$ is $x^{\ast}=a-b \mathrm{i}$. For matrices, the analogous concept is the conjugate transpose. The conjugate transpose of $𝑿=𝑨+𝑩 \mathrm{i}$ is $𝑿^{\ast}=𝑨^{\prime}-𝑩^{\prime} \mathrm{i}$. It is obtained by taking the transpose and taking the complex conjugate of each element.

**Note (addendum).** Mathematical completion: For $𝑿 = (x _ {ij}) \in ℂ^{k \times r}$, the conjugate transpose (`Matrix.conjTranspose` in `Mathlib`) has $(j, i)$ entry $(𝑿^{\ast}) _ {ji} = x _ {ij}^{\ast}$, satisfies $(𝑿^{\ast})^{\ast} = 𝑿$, $(𝑿 + 𝒀)^{\ast} = 𝑿^{\ast} + 𝒀^{\ast}$, $(c𝑿)^{\ast} = c^{\ast}𝑿^{\ast}$ for $c \in ℂ$, and $(𝑿𝒀)^{\ast} = 𝒀^{\ast}𝑿^{\ast}$ for conformable $𝒀 \in ℂ^{r \times s}$, and reduces to the ordinary transpose $𝑿^{\prime}$ if and only if $𝑿$ is real. On $ℂ^{k}$, inner products, lengths, and orthogonality must use the Hermitian form $\langle 𝒙, 𝒚 \rangle := 𝒙^{\ast}𝒚 = \sum _ {j=1}^{k} x _ {j}^{\ast}y _ {j}$ (with $\Vert 𝒙\Vert _ {2}^{2} = 𝒙^{\ast}𝒙 = \sum _ {j=1}^{k} \vert x _ {j}\vert^{2} \gt 0$ for $𝒙 \ne 𝟎$) rather than the unbarred bilinear form $𝒙^{\prime}𝒙$, which can vanish on non-zero complex vectors (e.g., $𝒙 = (1, \mathrm{i})^{\prime}$ gives $𝒙^{\prime}𝒙 = 1 + \mathrm{i}^{2} = 0$ whereas $𝒙^{\ast}𝒙 = 2$; Horn and Johnson (2012, Section 0.2.5)).

**Note.** Section A.2 Complex Matrices. Source passage: Appendix_A/Appendix_A.md, lines 112-116; manuscript p. 959.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.3 matrix addition)

**Depends on:** Definition (A.1 scalars vectors and matrices)

**Statement.**
If the matrices $𝑨=\left(a _ {i j}\right)$ and $𝑩=\left(b _ {i j}\right)$ are of the same order, we define the sum

$$
    𝑨+𝑩=\left(a _ {i j}+b _ {i j}\right) .
$$

Matrix addition follows the commutative and associative laws:

$$
    \begin{aligned}
    𝑨+𝑩 & =𝑩+𝑨 \cr
    𝑨+(𝑩+𝑪) & =(𝑨+𝑩)+𝑪 .
    \end{aligned}
$$

**Note.** Section A.3 Matrix Addition. Source passage: Appendix_A/Appendix_A.md, lines 120-133; manuscript p. 960.

---

### Definition (A.4 scalar product vector inner product and orthogonality)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.1 matrix transpose)

**Statement.**
If $𝑨$ is $k \times r$ and $c$ is real, we define their product as

$$
    𝑨 c=c 𝑨=\left(a _ {i j} c\right) .
$$

If $𝒂$ and $𝒃$ are both $k \times 1$ then their inner product is

$$
    𝒂^{\prime} 𝒃=a _ {1} b _ {1}+a _ {2} b _ {2}+\cdots+a _ {k} b _ {k}=\sum _ {j=1}^{k} a _ {j} b _ {j} .
$$

Note that $𝒂^{\prime} 𝒃=𝒃^{\prime} 𝒂$. We say that two vectors $𝒂$ and $𝒃$ are **orthogonal** if $𝒂^{\prime} 𝒃=0$.

**Note.** Section A.4 Matrix Multiplication. Source passage: Appendix_A/Appendix_A.md, lines 137-149; manuscript p. 960.

---

### Definition (A.4 matrix multiplication)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.3 matrix addition), Definition (A.4 scalar product vector inner product and orthogonality)

**Statement.**
If $𝑨$ is $k \times r$ and $𝑩$ is $r \times s$, so that the number of columns of $𝑨$ equals the number of rows of $𝑩$, we say that $𝑨$ and $𝑩$ are **conformable**. In this event the matrix product $𝑨 𝑩$ is defined. Writing $𝑨$ as a set of row vectors and $𝑩$ as a set of column vectors (each of length $r$ ), then the matrix product is defined as

$$
    𝑨 𝑩=\left[\begin{array}{c}
    𝒂 _ {1}^{\prime} \cr
    𝒂 _ {2}^{\prime} \cr
    \vdots \cr
    𝒂 _ {k}^{\prime}
    \end{array}\right]\left[\begin{array}{llll}
    𝒃 _ {1} & 𝒃 _ {2} & \cdots & 𝒃 _ {s}
    \end{array}\right]=\left[\begin{array}{cccc}
    𝒂 _ {1}^{\prime} 𝒃 _ {1} & 𝒂 _ {1}^{\prime} 𝒃 _ {2} & \cdots & 𝒂 _ {1}^{\prime} 𝒃 _ {s} \cr
    𝒂 _ {2}^{\prime} 𝒃 _ {1} & 𝒂 _ {2}^{\prime} 𝒃 _ {2} & \cdots & 𝒂 _ {2}^{\prime} 𝒃 _ {s} \cr
    \vdots & \vdots & & \vdots \cr
    𝒂 _ {k}^{\prime} 𝒃 _ {1} & 𝒂 _ {k}^{\prime} 𝒃 _ {2} & \cdots & 𝒂 _ {k}^{\prime} 𝒃 _ {s}
    \end{array}\right] .
$$

Matrix multiplication is not commutative: in general $𝑨 𝑩 \neq 𝑩 𝑨$. However, it is associative and distributive:

$$
    \begin{gathered}
    𝑨(𝑩 𝑪)=(𝑨 𝑩) 𝑪 \cr
    𝑨(𝑩+𝑪)=𝑨 𝑩+𝑨 𝑪 .
    \end{gathered}
$$

**Note (addendum).** Mathematical completion: Entrywise, for $𝑨 = (a _ {i\ell}) \in ℝ^{k \times r}$ and $𝑩 = (b _ {\ell j}) \in ℝ^{r \times s}$, $(𝑨𝑩) _ {ij} = \sum _ {\ell=1}^{r} a _ {i\ell}b _ {\ell j}$ ($1 \le i \le k, 1 \le j \le s$; `Matrix.mul_apply` in `Mathlib`). Exact conformability and proofs of the stated and companion ring laws: (1) *Associativity* (`Matrix.mul_assoc`): for $𝑨 \in ℝ^{k \times r}$, $𝑩 \in ℝ^{r \times s}$, and $𝑪 \in ℝ^{s \times m}$, exchanging the two finite sums gives $(𝑨(𝑩𝑪)) _ {it} = \sum _ {\ell=1}^{r} a _ {i\ell}(\sum _ {j=1}^{s} b _ {\ell j}c _ {jt}) = \sum _ {j=1}^{s}(\sum _ {\ell=1}^{r} a _ {i\ell}b _ {\ell j})c _ {jt} = ((𝑨𝑩)𝑪) _ {it}$; (2) *Left and right distributivity* (`Matrix.mul_add`, `Matrix.add_mul`): for $𝑨 \in ℝ^{k \times r}$ and $𝑩, 𝑪 \in ℝ^{r \times s}$, $(𝑨(𝑩 + 𝑪)) _ {ij} = \sum _ {\ell=1}^{r} a _ {i\ell}(b _ {\ell j} + c _ {\ell j}) = (𝑨𝑩) _ {ij} + (𝑨𝑪) _ {ij}$, and similarly $(𝑫 + 𝑬)𝑩 = 𝑫𝑩 + 𝑬𝑩$ for $𝑫, 𝑬 \in ℝ^{k \times r}$; (3) *Reverse-order transpose* (`Matrix.transpose_mul`, used throughout Appendix A): $((𝑨𝑩)^{\prime}) _ {ji} = (𝑨𝑩) _ {ij} = \sum _ {\ell=1}^{r} a _ {i\ell}b _ {\ell j} = \sum _ {\ell=1}^{r} (𝑩^{\prime}) _ {j\ell}(𝑨^{\prime}) _ {\ell i} = (𝑩^{\prime}𝑨^{\prime}) _ {ji}$, so $(𝑨𝑩)^{\prime} = 𝑩^{\prime}𝑨^{\prime}$. Non-commutativity holds even for square ${2 \times 2}$ matrices: $\bigl[\substack{1\cr 0}\mkern4mu \substack{1\cr 1}\bigr]\bigl[\substack{1\cr 1}\mkern4mu \substack{0\cr 1}\bigr] = \bigl[\substack{2\cr 1}\mkern4mu \substack{1\cr 1}\bigr] \ne \bigl[\substack{1\cr 1}\mkern4mu \substack{1\cr 2}\bigr] = \bigl[\substack{1\cr 1}\mkern4mu \substack{0\cr 1}\bigr]\bigl[\substack{1\cr 0}\mkern4mu \substack{1\cr 1}\bigr]$.

**Note.** Section A.4 Matrix Multiplication. Source passage: Appendix_A/Appendix_A.md, lines 151-176; manuscript p. 960.

---

### Definition (A.4 partitioned matrix multiplication)

**Depends on:** Definition (A.1 identity matrix), Definition (A.1 partitioned matrix), Definition (A.4 matrix multiplication)

**Statement.**
An alternative way to write the matrix product is to use matrix partitions. For example,

$$
    𝑨 𝑩=\left[\begin{array}{ll}
    𝑨 _ {11} & 𝑨 _ {12} \cr
    𝑨 _ {21} & 𝑨 _ {22}
    \end{array}\right]\left[\begin{array}{ll}
    𝑩 _ {11} & 𝑩 _ {12} \cr
    𝑩 _ {21} & 𝑩 _ {22}
    \end{array}\right]=\left[\begin{array}{ll}
    𝑨 _ {11} 𝑩 _ {11}+𝑨 _ {12} 𝑩 _ {21} & 𝑨 _ {11} 𝑩 _ {12}+𝑨 _ {12} 𝑩 _ {22} \cr
    𝑨 _ {21} 𝑩 _ {11}+𝑨 _ {22} 𝑩 _ {21} & 𝑨 _ {21} 𝑩 _ {12}+𝑨 _ {22} 𝑩 _ {22}
    \end{array}\right] .
$$

As another example,

$$
    \begin{aligned}
    𝑨𝑩 & =\left[\begin{array}{llll}
    𝑨 _ {1} & 𝑨 _ {2} & \cdots & 𝑨 _ {r}
    \end{array}\right]\left[\begin{array}{c}
    𝑩 _ {1} \cr
    𝑩 _ {2} \cr
    \vdots \cr
    𝑩 _ {r}
    \end{array}\right] \cr
    & =𝑨 _ {1} 𝑩 _ {1}+𝑨 _ {2} 𝑩 _ {2}+\cdots+𝑨 _ {r} 𝑩 _ {r} \cr
    & =\sum _ {j=1}^{r} 𝑨 _ {j} 𝑩 _ {j} .
    \end{aligned}
$$

An important property of the identity matrix is that if $𝑨$ is $k \times r$ then $𝑨 𝑰 _ {r}=𝑨$ and $𝑰 _ {k} 𝑨=𝑨$.

**Note (addendum).** Mathematical completion: Partitioned multiplication $(𝑨𝑩) _ {it} = \sum _ {\ell=1}^{q} 𝑨 _ {i\ell}𝑩 _ {\ell t}$ requires *conformal block partitioning* (`Matrix.fromBlocks_multiply` in `Mathlib`; Horn and Johnson (2012, Section 0.7.2)): if $𝑨 = (𝑨 _ {i\ell})$ has block dimensions $(m _ {1}, \dots, m _ {p}) \times (r _ {1}, \dots, r _ {q})$ and $𝑩 = (𝑩 _ {\ell t})$ has block dimensions $(r _ {1}^{\prime}, \dots, r _ {q^{\prime}}^{\prime}) \times (s _ {1}, \dots, s _ {u})$, then not only must the total inner dimension match ($\sum _ {\ell=1}^{q} r _ {\ell} = \sum _ {\ell=1}^{q^{\prime}} r _ {\ell}^{\prime}$), but the intermediate block partition must agree block-by-block ($q = q^{\prime}$ and $r _ {\ell} = r _ {\ell}^{\prime}$ for every $\ell = 1, \dots, q$) so each product $𝑨 _ {i\ell}𝑩 _ {\ell t} \in ℝ^{m _ {i} \times s _ {t}}$ is defined. Splitting the scalar sum $\sum _ {\nu=1}^{R} a _ {\alpha\nu}b _ {\nu\beta}$ along the contiguous index blocks of lengths $r _ {1}, \dots, r _ {q}$ then yields the block formula directly.

**Note.** Section A.4 Matrix Multiplication. Source passage: Appendix_A/Appendix_A.md, lines 178-210; manuscript p. 960-961.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.4 orthogonal and orthonormal matrices)

**Depends on:** Definition (A.1 identity matrix), Definition (A.4 matrix multiplication)

**Statement.**
We say two matrices $𝑨$ and $𝑩$ are **orthogonal** if $𝑨^{\prime} 𝑩=0$. This means that all columns of $𝑨$ are orthogonal with all columns of $𝑩$.

The $k \times r$ matrix $𝑯, r \leq k$, is called **orthonormal** if $𝑯^{\prime} 𝑯=𝑰 _ {r}$. This means that the columns of $𝑯$ are mutually orthogonal and each column is normalized to have unit length.

**Note (addendum).** Mathematical completion: Note the standard rectangular-versus-square distinction: in linear algebra and `Mathlib` (`Matrix.orthogonalGroup`), an *orthogonal matrix* is square ($r = k$) with $𝑯^{\prime}𝑯 = 𝑰 _ {k}$ (which then also satisfies $𝑯𝑯^{\prime} = 𝑰 _ {k}$), whereas a rectangular $k \times r$ matrix $𝑯$ with $r \lt k$ and $𝑯^{\prime}𝑯 = 𝑰 _ {r}$ is *semi-orthogonal* (has orthonormal columns, defining a linear isometry $ℝ^{r} \hookrightarrow ℝ^{k}$). When $r \lt k$, $𝑯𝑯^{\prime} \in ℝ^{k \times k}$ is **not** $𝑰 _ {k}$ (since $\mathop{\mathrm{rank}}\nolimits(𝑯𝑯^{\prime}) = r \lt k$; e.g., $𝑯 = (1, 0)^{\prime}$ gives $𝑯^{\prime}𝑯 = 1$ while $𝑯𝑯^{\prime} = \mathop{\mathrm{diag}}\nolimits(1, 0) \ne 𝑰 _ {2}$), but is instead the symmetric idempotent orthogonal projector onto $\mathop{\mathrm{col}}\nolimits(𝑯)$.

**Note.** Section A.4 Matrix Multiplication. Source passage: Appendix_A/Appendix_A.md, lines 212-214; manuscript p. 961.

---

### Definition (A.5 trace)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.1 identity matrix), Definition (A.3 matrix addition), Definition (A.4 scalar product vector inner product and orthogonality)

**Statement.**
The **trace** of a $k \times k$ square matrix $𝑨$ is the sum of its diagonal elements

$$
    \mathop{\mathrm{tr}}\nolimits(𝑨)=\sum _ {i=1}^{k} a _ {i i} .
$$

Some straightforward properties for square matrices $𝑨$ and $𝑩$ and real $c$ are

$$
    \begin{aligned}
    \mathop{\mathrm{tr}}\nolimits(c 𝑨) & =c \mathop{\mathrm{tr}}\nolimits(𝑨) \cr
    \mathop{\mathrm{tr}}\nolimits\left(𝑨^{\prime}\right) & =\mathop{\mathrm{tr}}\nolimits(𝑨) \cr
    \mathop{\mathrm{tr}}\nolimits(𝑨+𝑩) & =\mathop{\mathrm{tr}}\nolimits(𝑨)+\mathop{\mathrm{tr}}\nolimits(𝑩) \cr
    \mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {k}\right) & =k .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: For $𝑨 = (a _ {ij}), 𝑩 = (b _ {ij}) \in ℝ^{k \times k}$ and $c \in ℝ$ (`Matrix.trace` in `Mathlib`; note $\mathop{\mathrm{tr}}\nolimits(𝑨 + 𝑩)$ requires $𝑨$ and $𝑩$ to share the same square dimension $k \times k$), the four listed identities follow directly from finite-sum linearity and diagonal invariance under transposition: $\mathop{\mathrm{tr}}\nolimits(c𝑨) = \sum _ {i=1}^{k} (ca _ {ii}) = c\sum _ {i=1}^{k} a _ {ii} = c\mathop{\mathrm{tr}}\nolimits(𝑨)$, $\mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}) = \sum _ {i=1}^{k} (𝑨^{\prime}) _ {ii} = \sum _ {i=1}^{k} a _ {ii} = \mathop{\mathrm{tr}}\nolimits(𝑨)$, $\mathop{\mathrm{tr}}\nolimits(𝑨 + 𝑩) = \sum _ {i=1}^{k} (a _ {ii} + b _ {ii}) = \mathop{\mathrm{tr}}\nolimits(𝑨) + \mathop{\mathrm{tr}}\nolimits(𝑩)$, and $\mathop{\mathrm{tr}}\nolimits(𝑰 _ {k}) = \sum _ {i=1}^{k} 1 = k$.

**Note.** Section A.5 Trace. Source passage: Appendix_A/Appendix_A.md, lines 218-233; manuscript p. 961.

---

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

---

### Definition (A.6 matrix rank nonsingularity and inverse)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.1 identity matrix), Definition (A.4 matrix multiplication)

**Statement.**
The rank of the $k \times r$ matrix $(r \leq k)$

$$
    𝑨=\left[\begin{array}{llll}
    𝒂 _ {1} & 𝒂 _ {2} & \cdots & 𝒂 _ {r}
    \end{array}\right]
$$

is the number of linearly independent columns $𝒂 _ {j}$ and is written as $\mathop{\mathrm{rank}}\nolimits(𝑨)$. We say that $𝑨$ has full rank if $\mathop{\mathrm{rank}}\nolimits(𝑨)=r$.

A square $k \times k$ matrix $𝑨$ is said to be **nonsingular** if it is has full rank, e.g. $\mathop{\mathrm{rank}}\nolimits(𝑨)=k$. This means that there is no $k \times 1 𝒄 \neq 0$ such that $𝑨 𝒄=0$.

If a square $k \times k$ matrix $𝑨$ is nonsingular then there exists a unique matrix $k \times k$ matrix $𝑨^{-1}$ called the **inverse** of $𝑨$ which satisfies

$$
    𝑨 𝑨^{-1}=𝑨^{-1} 𝑨=𝑰 _ {k} .
$$

**Note (addendum).** Mathematical completion: Three foundational completions (`Matrix.rank` in `Mathlib`; Horn and Johnson (2012, Section 0.4) and Magnus and Neudecker (2019, Theorem 1.1)): (1) *Arbitrary rectangular dimensions*: Dropping the restriction $r \le k$, for any $𝑨 \in ℝ^{k \times r}$, column rank equals row rank ($\dim\mathop{\mathrm{col}}\nolimits(𝑨) = \dim\mathop{\mathrm{row}}\nolimits(𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨^{\prime}) \le \min(k, r){}$): if $m := \dim\mathop{\mathrm{col}}\nolimits(𝑨)$ has basis columns in $𝑭 \in ℝ^{k \times m}$, then $𝑨 = 𝑭𝑮$ for some $𝑮 \in ℝ^{m \times r}$, so $\mathop{\mathrm{row}}\nolimits(𝑨)$ is spanned by the $m$ rows of $𝑮$ ($\dim\mathop{\mathrm{row}}\nolimits(𝑨) \le m$), and applying the same argument to $𝑨^{\prime}$ gives equality; 'full rank' in general means $\mathop{\mathrm{rank}}\nolimits(𝑨) = \min(k, r)$ (full column rank $r$ when $r \le k$, full row rank $k$ when $k \le r$). (2) *Sylvester, Frobenius, and Gram rank relations*: Restricting $L _ {𝑨} : ℝ^{r} \to ℝ^{k}$ to $\mathop{\mathrm{col}}\nolimits(𝑩)$ ($𝑩 \in ℝ^{r \times s}$) gives $\mathop{\mathrm{rank}}\nolimits(𝑩) - \mathop{\mathrm{rank}}\nolimits(𝑨𝑩) = \dim(\ker(𝑨) \cap \mathop{\mathrm{col}}\nolimits(𝑩)) \le \dim\ker(𝑨) = r - \mathop{\mathrm{rank}}\nolimits(𝑨)$, yielding $\mathop{\mathrm{rank}}\nolimits(𝑨) + \mathop{\mathrm{rank}}\nolimits(𝑩) - r \le \mathop{\mathrm{rank}}\nolimits(𝑨𝑩) \le \min(\mathop{\mathrm{rank}}\nolimits(𝑨), \mathop{\mathrm{rank}}\nolimits(𝑩))$ (Sylvester's rank inequality; Horn and Johnson (2012, Section 0.4.5)) and, via $\ker(𝑨) \cap \mathop{\mathrm{col}}\nolimits(𝑩𝑪) \subseteq \ker(𝑨) \cap \mathop{\mathrm{col}}\nolimits(𝑩)$, Frobenius's inequality $\mathop{\mathrm{rank}}\nolimits(𝑨𝑩) + \mathop{\mathrm{rank}}\nolimits(𝑩𝑪) \le \mathop{\mathrm{rank}}\nolimits(𝑩) + \mathop{\mathrm{rank}}\nolimits(𝑨𝑩𝑪)$; moreover, over $ℝ$, $𝑨^{\prime}𝑨𝒙 = 𝟎 \implies \Vert{𝑨𝒙}\Vert^{2} = 𝒙^{\prime}𝑨^{\prime}𝑨𝒙 = 0 \implies {𝑨𝒙} = 𝟎$, so $\ker(𝑨^{\prime}𝑨) = \ker(𝑨)$ and $\mathop{\mathrm{rank}}\nolimits(𝑨^{\prime}𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨𝑨^{\prime})$. (3) *Existence and uniqueness of* $𝑨^{-1}$: For $𝑨 \in ℝ^{k \times k}$, rank-nullity $k = \mathop{\mathrm{rank}}\nolimits(𝑨) + \dim\ker(𝑨)$ implies $\mathop{\mathrm{rank}}\nolimits(𝑨) = k \iff \ker(𝑨) = \lbrace 𝟎\rbrace \iff \mathop{\mathrm{col}}\nolimits(𝑨) = ℝ^{k}$. Thus for each standard basis vector $𝒆 _ {j} \in ℝ^{k}$ there exists a unique $𝒃 _ {j} \in ℝ^{k}$ with $𝑨𝒃 _ {j} = 𝒆 _ {j}$; setting $𝑩 := [𝒃 _ {1} \cdots 𝒃 _ {k}]$ gives $𝑨𝑩 = 𝑰 _ {k}$, whence $𝑨(𝑩𝑨 - 𝑰 _ {k}) = (𝑨𝑩)𝑨 - 𝑨 = 𝟎$ and $\ker(𝑨) = \lbrace 𝟎\rbrace$ force $𝑩𝑨 = 𝑰 _ {k}$. If $𝑪$ also satisfies $𝑨𝑪 = 𝑪𝑨 = 𝑰 _ {k}$, then $𝑪 = (𝑩𝑨)𝑪 = 𝑩(𝑨𝑪) = 𝑩$.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 259-275; manuscript p. 961.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Result (A.6 basic properties of matrix inverses)

**Depends on:** Definition (A.4 orthogonal and orthonormal matrices), Definition (A.6 matrix rank nonsingularity and inverse)

**Regime.** Deterministic; nonsingular square matrices A and C (with A + C and A^{-1} + C^{-1} nonsingular where inverted) and k x k orthonormal matrix H.

**Delivers.** Algebraic identities for inverses of transposes, products, sums, and square orthonormal matrices.

**Statement.**
For non-singular $𝑨$ and $𝑪$ some important properties include

$$
    \begin{aligned}
    𝑨 𝑨^{-1} & =𝑨^{-1} 𝑨=𝑰 _ {k} \cr
    \left(𝑨^{-1}\right)^{\prime} & =\left(𝑨^{\prime}\right)^{-1} \cr
    (𝑨 𝑪)^{-1} & =𝑪^{-1} 𝑨^{-1} \cr
    (𝑨+𝑪)^{-1} & =𝑨^{-1}\left(𝑨^{-1}+𝑪^{-1}\right)^{-1} 𝑪^{-1} \cr
    𝑨^{-1}-(𝑨+𝑪)^{-1} & =𝑨^{-1}\left(𝑨^{-1}+𝑪^{-1}\right)^{-1} 𝑨^{-1} .
    \end{aligned}
$$

If a $k \times k$ matrix $𝑯$ is orthonormal (so that $𝑯^{\prime} 𝑯=𝑰 _ {k}$ ) then $𝑯$ is nonsingular and $𝑯^{-1}=𝑯^{\prime}$. Furthermore, $𝑯 𝑯^{\prime}=𝑰 _ {k}$ and $𝑯^{\prime-1}=𝑯$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of matrix inverse identities): Assume $k \ge 1$ and nonsingular $𝑨, 𝑪 \in ℝ^{k \times k}$, and in the fourth and fifth lines additionally assume $𝑨 + 𝑪$ is nonsingular (essential: for $𝑨 = 𝑰 _ {k}$ and $𝑪 = -𝑰 _ {k}$, both $𝑨$ and $𝑪$ are nonsingular, yet $𝑨 + 𝑪 = 𝟎$ and $𝑨^{-1} + 𝑪^{-1} = 𝟎$ are singular). *Proof* (by uniqueness of two-sided inverses in `Definition (A.6 matrix rank nonsingularity and inverse)`): (1) $𝑨𝑨^{-1} = 𝑨^{-1}𝑨 = 𝑰 _ {k}$ holds by definition. (2) Applying $(𝑿𝒀)^{\prime} = 𝒀^{\prime}𝑿^{\prime}$ (`Definition (A.4 matrix multiplication)`) to $𝑨𝑨^{-1} = 𝑰 _ {k}$ and $𝑨^{-1}𝑨 = 𝑰 _ {k}$ gives $(𝑨^{-1})^{\prime}𝑨^{\prime} = 𝑰 _ {k}$ and $𝑨^{\prime}(𝑨^{-1})^{\prime} = 𝑰 _ {k}$, so $(𝑨^{\prime})^{-1} = (𝑨^{-1})^{\prime}$. (3) $(𝑨𝑪)(𝑪^{-1}𝑨^{-1}) = 𝑨(𝑪𝑪^{-1})𝑨^{-1} = 𝑨𝑨^{-1} = 𝑰 _ {k}$ and $(𝑪^{-1}𝑨^{-1})(𝑨𝑪) = 𝑰 _ {k}$, so $(𝑨𝑪)^{-1} = 𝑪^{-1}𝑨^{-1}$. (4) Factor $𝑨 + 𝑪 = 𝑪(𝑨^{-1} + 𝑪^{-1})𝑨$: since $𝑨$ and $𝑪$ are nonsingular, $𝑨 + 𝑪$ is nonsingular if and only if $𝑨^{-1} + 𝑪^{-1}$ is nonsingular, in which case iterating (3) yields $(𝑨 + 𝑪)^{-1} = 𝑨^{-1}(𝑨^{-1} + 𝑪^{-1})^{-1}𝑪^{-1}$ (and symmetrically $𝑪^{-1}(𝑨^{-1} + 𝑪^{-1})^{-1}𝑨^{-1}$ from $𝑨 + 𝑪 = 𝑨(𝑨^{-1} + 𝑪^{-1})𝑪$; Searle / Hua identity). (5) Using (4), $𝑨^{-1} - (𝑨 + 𝑪)^{-1} = 𝑨^{-1}(𝑨^{-1} + 𝑪^{-1})^{-1}[(𝑨^{-1} + 𝑪^{-1}) - 𝑪^{-1}] = 𝑨^{-1}(𝑨^{-1} + 𝑪^{-1})^{-1}𝑨^{-1}$. (6) If $𝑯 \in ℝ^{k \times k}$ satisfies $𝑯^{\prime}𝑯 = 𝑰 _ {k}$, then $𝑯𝒄 = 𝟎 \implies 𝒄 = 𝑯^{\prime}𝑯𝒄 = 𝟎$, so $\mathop{\mathrm{rank}}\nolimits(𝑯) = k$ and $𝑯^{-1}$ exists; right-multiplying $𝑯^{\prime}𝑯 = 𝑰 _ {k}$ by $𝑯^{-1}$ gives $𝑯^{\prime} = 𝑯^{-1}$, whence $𝑯𝑯^{\prime} = 𝑯𝑯^{-1} = 𝑰 _ {k}$ and $(𝑯^{\prime})^{-1} = (𝑯^{-1})^{-1} = 𝑯$.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 277-289; manuscript p. 962.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L135-L152). Also: [`result_A_6_add_inv_identities_iff`](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L89-L106)

---

### Result (A.6 Woodbury matrix identity)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse)

**Regime.** Deterministic; nonsingular matrix A and conformable matrices B, C, D such that A + BCD and C + CDA^{-1}BC are nonsingular.

**Delivers.** Woodbury matrix identity for (A + BCD)^{-1}.

**Statement.**
Another useful result for non-singular $𝑨$ is known as the **Woodbury matrix identity**

$$
    (𝑨+𝑩 𝑪 𝑫)^{-1}=𝑨^{-1}-𝑨^{-1} 𝑩 𝑪\left(𝑪+𝑪 𝑫 𝑨^{-1} 𝑩 𝑪\right)^{-1} 𝑪 𝑫 𝑨^{-1} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (exact invertibility hypotheses and omitted proof of Woodbury identity): Let $𝑨 \in ℝ^{k \times k}$ be nonsingular, $𝑩 \in ℝ^{k \times m}$, $𝑪 \in ℝ^{m \times m}$, and $𝑫 \in ℝ^{m \times k}$ ($k, m \ge 1$; Horn and Johnson (2012, Section 0.7.4)). Because $𝑴 := 𝑪 + 𝑪𝑫𝑨^{-1}𝑩𝑪 = 𝑪(𝑰 _ {m} + 𝑫𝑨^{-1}𝑩𝑪)$, nonsingularity of the printed middle factor $𝑴$ requires **both** $𝑪$ and $𝑰 _ {m} + 𝑫𝑨^{-1}𝑩𝑪$ (equivalently $𝑪^{-1} + 𝑫𝑨^{-1}𝑩$, since $𝑴 = 𝑪(𝑪^{-1} + 𝑫𝑨^{-1}𝑩)𝑪$) to be nonsingular (if $𝑪 = 𝟎 _ {m \times m}$, $𝑨 + 𝑩𝑪𝑫 = 𝑨$ is invertible while $𝑴 = 𝟎$ is singular; if $k = m = 1, A = 1, B = 1, C = -1, D = 1$, then $C^{-1} + D A^{-1}B = 0$ and $A + B C D = 0$ is singular). Conversely, once $𝑨$ and $𝑴$ are nonsingular, $𝑨 + 𝑩𝑪𝑫$ is automatically nonsingular and equals $𝑹^{-1}$ where $𝑹 := 𝑨^{-1} - 𝑨^{-1}𝑩𝑪𝑴^{-1}𝑪𝑫𝑨^{-1}$. *Proof*: Direct multiplication using $𝑪 + 𝑪𝑫𝑨^{-1}𝑩𝑪 = 𝑴$ gives $(𝑨 + 𝑩𝑪𝑫)𝑹$ ${} = 𝑰 _ {k} + 𝑩𝑪𝑫𝑨^{-1} - 𝑩𝑪𝑴^{-1}𝑪𝑫𝑨^{-1} - 𝑩𝑪𝑫𝑨^{-1}𝑩𝑪𝑴^{-1}𝑪𝑫𝑨^{-1}$ ${} = 𝑰 _ {k} + 𝑩𝑪𝑫𝑨^{-1} - 𝑩(𝑪 + 𝑪𝑫𝑨^{-1}𝑩𝑪)𝑴^{-1}𝑪𝑫𝑨^{-1}$ ${} = 𝑰 _ {k} + 𝑩𝑪𝑫𝑨^{-1} - 𝑩𝑪𝑫𝑨^{-1}$ ${} = 𝑰 _ {k}$, and symmetrically $𝑹(𝑨 + 𝑩𝑪𝑫) = 𝑰 _ {k} + 𝑨^{-1}𝑩𝑪𝑫 - 𝑨^{-1}𝑩𝑪𝑴^{-1}(𝑪 + 𝑪𝑫𝑨^{-1}𝑩𝑪)𝑫 = 𝑰 _ {k}$. Cancelling $𝑪$ via $𝑪𝑴^{-1}𝑪 = (𝑪^{-1} + 𝑫𝑨^{-1}𝑩)^{-1}$ recovers the standard Sherman–Morrison–Woodbury form $(𝑨 + 𝑩𝑪𝑫)^{-1} = 𝑨^{-1} - 𝑨^{-1}𝑩(𝑪^{-1} + 𝑫𝑨^{-1}𝑩)^{-1}𝑫𝑨^{-1}$, and setting $𝑪 = 𝑰 _ {m}$ gives the push-through form $(𝑨 + 𝑩𝑫)^{-1} = 𝑨^{-1} - 𝑨^{-1}𝑩(𝑰 _ {m} + 𝑫𝑨^{-1}𝑩)^{-1}𝑫𝑨^{-1}$ requiring only $𝑰 _ {m} + 𝑫𝑨^{-1}𝑩$ nonsingular.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 291-295; manuscript p. 962.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L156-L165). Also: [`result_A_6_woodbury_matrix_identity_isUnit`](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L167-L189)

---

### Result (A.6 Sherman-Morrison formula)

**Depends on:** Result (A.6 Woodbury matrix identity)

**Regime.** Deterministic; nonsingular k x k matrix A and k x 1 vector b such that 1 + b'A^{-1}b != 0 (or 1 - b'A^{-1}b != 0).

**Delivers.** Rank-one update inverse formulas for (A + bb')^{-1} and (A - bb')^{-1} in (A.2).

**Statement.**
In particular, for $𝑪=1, 𝑩=𝒃$, and $𝑫=𝒃^{\prime}$ for vector $𝒃$, we find the **Sherman–Morrison formula**

$$
    \left(𝑨+𝒃 𝒃^{\prime}\right)^{-1}=𝑨^{-1}-\left(1+𝒃^{\prime} 𝑨^{-1} 𝒃\right)^{-1} 𝑨^{-1} 𝒃 𝒃^{\prime} 𝑨^{-1}
$$

and similarly using $𝑪=-1$

$$
    \left(𝑨-𝒃 𝒃^{\prime}\right)^{-1}=𝑨^{-1}+\left(1-𝒃^{\prime} 𝑨^{-1} 𝒃\right)^{-1} 𝑨^{-1} 𝒃 𝒃^{\prime} 𝑨^{-1} . \qquad (\text{A.2})
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (exact scalar-denominator hypotheses and omitted derivation): Assume $k \ge 1$, nonsingular $𝑨 \in ℝ^{k \times k}$, and $𝒃 \in ℝ^{k}$ (Horn and Johnson (2012, Section 0.7.4)). The first formula requires $1 + 𝒃^{\prime}𝑨^{-1}𝒃 \ne 0$ (automatic when $𝑨 \gt 0$, since $𝑨^{-1} \gt 0$ implies $𝒃^{\prime}𝑨^{-1}𝒃 \ge 0$, whereas $k = 1, A = -1, b = 1$ gives $1 + b^{\prime}A^{-1}b = 0$ and singular $A + bb^{\prime} = 0$), and (A.2) requires $1 - 𝒃^{\prime}𝑨^{-1}𝒃 \ne 0$ (which can fail even when $𝑨 \gt 0$: for $𝑨 = 𝑰 _ {k}$ and $𝒃 = 𝒆 _ {1}$, $1 - 𝒃^{\prime}𝑨^{-1}𝒃 = 0$ and $𝑰 _ {k} - 𝒆 _ {1}𝒆 _ {1}^{\prime}$ is singular). *Proof*: Apply `Result (A.6 Woodbury matrix identity)` with $m = 1$, $𝑩 = 𝒃 \in ℝ^{k \times 1}$, $𝑫 = 𝒃^{\prime} \in ℝ^{1 \times k}$, and ${1 \times 1}$ nonsingular $𝑪 = [1]$ (resp. $𝑪 = [-1]$): for $𝑪 = [1]$, $𝑪 + 𝑪𝑫𝑨^{-1}𝑩𝑪 = 1 + 𝒃^{\prime}𝑨^{-1}𝒃 \ne 0$ is a scalar that commutes past $𝑨^{-1}𝒃$, giving $(𝑨 + 𝒃𝒃^{\prime})^{-1} = 𝑨^{-1} - (1 + 𝒃^{\prime}𝑨^{-1}𝒃)^{-1}𝑨^{-1}𝒃𝒃^{\prime}𝑨^{-1}$; for $𝑪 = [-1]$, $𝑪 + 𝑪𝑫𝑨^{-1}𝑩𝑪 = -(1 - 𝒃^{\prime}𝑨^{-1}𝒃) \ne 0$ and $(-1)[-(1 - 𝒃^{\prime}𝑨^{-1}𝒃)]^{-1}(-1) = -(1 - 𝒃^{\prime}𝑨^{-1}𝒃)^{-1}$, flipping the outer minus sign to $+$ in (A.2). More generally, for $𝒖, 𝒗 \in ℝ^{k}$ with $1 + 𝒗^{\prime}𝑨^{-1}𝒖 \ne 0$, $(𝑨 + 𝒖𝒗^{\prime})^{-1} = 𝑨^{-1} - (1 + 𝒗^{\prime}𝑨^{-1}𝒖)^{-1}𝑨^{-1}𝒖𝒗^{\prime}𝑨^{-1}$.

**Note.** Obtained directly by specializing Result (A.6 Woodbury matrix identity) to $C=1$ (or $C=-1$), $𝑩=𝒃$, and $𝑫=𝒃^{\prime}$. Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 297-307; manuscript p. 962.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L309-L320)

---

[Next part](part_02.md)
