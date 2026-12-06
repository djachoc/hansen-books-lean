<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — appendix_a.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 68 entries (33 Definition, 4 Procedure, 24 Result, 7 Theorem); 7 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Definition (A.1 scalars vectors and matrices)

**Depends on:** none

**Statement.**
A **scalar** $a$ is a single number.

A **vector** $\boldsymbol{a}$ is a $k \times 1$ list of numbers typically arranged in a column. We write this as

$$
\boldsymbol{a}=\left(\begin{array}{c}
a_{1} \\
a_{2} \\
\vdots \\
a_{k}
\end{array}\right) .
$$

Equivalently, a vector $\boldsymbol{a}$ is an element of Euclidean $k$ space, written as $\boldsymbol{a} \in \mathbb{R}^{k}$. If $k=1$ then $\boldsymbol{a}$ is a scalar.

A **matrix** $\boldsymbol{A}$ is a $k \times r$ rectangular array of numbers, written as

$$
\boldsymbol{A}=\left[\begin{array}{cccc}
a_{11} & a_{12} & \cdots & a_{1 r} \\
a_{21} & a_{22} & \cdots & a_{2 r} \\
\vdots & \vdots & & \vdots \\
a_{k 1} & a_{k 2} & \cdots & a_{k r}
\end{array}\right] .
$$

By convention $a_{i j}$ refers to the element in the $i^{th}$ row and $j^{th}$ column of $\boldsymbol{A}$. If $r=1$ then $\boldsymbol{A}$ is a column vector. If $k=1$ then $\boldsymbol{A}$ is a row vector. If $r=k=1$, then $\boldsymbol{A}$ is a scalar.

A standard convention (which we will follow in this text whenever possible) is to denote scalars by lower-case italics $a$, vectors by lower-case bold italics $\boldsymbol{a}$, and matrices by upper-case bold italics $\boldsymbol{A}$. Sometimes a matrix $\boldsymbol{A}$ is denoted by the symbol $\left(a_{i j}\right)$.

A matrix can be written as a set of column vectors or as a set of row vectors. That is,

$$
\boldsymbol{A}=\left[\begin{array}{llll}
\boldsymbol{a}_{1} & \boldsymbol{a}_{2} & \cdots & \boldsymbol{a}_{r}
\end{array}\right]=\left[\begin{array}{c}
\boldsymbol{\alpha}_{1} \\
\boldsymbol{\alpha}_{2} \\
\vdots \\
\boldsymbol{\alpha}_{k}
\end{array}\right]
$$

where

$$
\boldsymbol{a}_{i}=\left[\begin{array}{c}
a_{1 i} \\
a_{2 i} \\
\vdots \\
a_{k i}
\end{array}\right]
$$

are column vectors and

$$
\boldsymbol{\alpha}_{j}=\left[\begin{array}{llll}
a_{j 1} & a_{j 2} & \cdots & a_{j r}
\end{array}\right]
$$

are row vectors.

**Note.** Section A.1 Notation. Source passage: Appendix_A/Appendix_A.md, lines 7-69; manuscript p. 958-959.

---

### Definition (A.1 matrix transpose)

**Depends on:** Definition (A.1 scalars vectors and matrices)

**Statement.**
The **transpose** of a matrix $\boldsymbol{A}$, denoted $\boldsymbol{A}^{\prime}, \boldsymbol{A}^{\top}$, or $\boldsymbol{A}^{t}$, is obtained by flipping the matrix on its diagonal. In most of the econometrics literature, and this textbook, we use $\boldsymbol{A}^{\prime}$, but in the mathematics literature $\boldsymbol{A}^{\top}$ is the convention. Thus

$$
\boldsymbol{A}^{\prime}=\left[\begin{array}{cccc}
a_{11} & a_{21} & \cdots & a_{k 1} \\
a_{12} & a_{22} & \cdots & a_{k 2} \\
\vdots & \vdots & & \vdots \\
a_{1 r} & a_{2 r} & \cdots & a_{k r}
\end{array}\right] .
$$

Alternatively, letting $\boldsymbol{B}=\boldsymbol{A}^{\prime}$, then $b_{i j}=a_{j i}$. Note that if $\boldsymbol{A}$ is $k \times r$, then $\boldsymbol{A}^{\prime}$ is $r \times k$. If $\boldsymbol{a}$ is a $k \times 1$ vector, then $\boldsymbol{a}^{\prime}$ is a $1 \times k$ row vector.

**Note.** Section A.1 Notation. Source passage: Appendix_A/Appendix_A.md, lines 71-82; manuscript p. 959.

---

### Definition (A.1 square symmetric diagonal and triangular matrices)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.1 matrix transpose)

**Statement.**
A matrix is **square** if $k=r$. A square matrix is **symmetric** if $\boldsymbol{A}=\boldsymbol{A}^{\prime}$, which requires $a_{i j}=a_{j i}$. A square matrix is **diagonal** if the off-diagonal elements are all zero, so that $a_{i j}=0$ if $i \neq j$. A square matrix is **upper (lower) diagonal** if all elements below (above) the diagonal equal zero.

**Note (addendum).** Mathematical completion: For $\boldsymbol{A} = (a_{ij}) \in \mathbb{R}^{k \times k}$ (`Matrix (Fin k) (Fin k) ℝ` in `Mathlib`), symmetry $\boldsymbol{A} = \boldsymbol{A}^{\prime}$ requires $a_{ij} = a_{ji}$ for all $1 \le i, j \le k$ (`Matrix.IsSymm`). What the text calls 'upper (lower) diagonal' is standardly termed **upper (lower) triangular** (matching `Theorem A.1` item 10 and Sections A.13, A.16, and A.17): $\boldsymbol{A}$ is upper triangular if $a_{ij} = 0$ whenever $i > j$ (`Matrix.BlockTriangular`), lower triangular if $a_{ij} = 0$ whenever $i < j$, and diagonal if and only if $\boldsymbol{A}$ is simultaneously upper and lower triangular ($a_{ij} = 0$ for all $i \ne j$).

**Note.** Section A.1 Notation. Source passage: Appendix_A/Appendix_A.md, lines 84-84; manuscript p. 959.

---

### Definition (A.1 identity matrix)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices)

**Statement.**
An important diagonal matrix is the **identity matrix**, which has ones on the diagonal. The $k \times k$ identity matrix is denoted as

$$
\boldsymbol{I}_{k}=\left[\begin{array}{cccc}
1 & 0 & \cdots & 0 \\
0 & 1 & \cdots & 0 \\
\vdots & \vdots & & \vdots \\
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
\boldsymbol{A}=\left[\begin{array}{cccc}
\boldsymbol{A}_{11} & \boldsymbol{A}_{12} & \cdots & \boldsymbol{A}_{1 r} \\
\boldsymbol{A}_{21} & \boldsymbol{A}_{22} & \cdots & \boldsymbol{A}_{2 r} \\
\vdots & \vdots & & \vdots \\
\boldsymbol{A}_{k 1} & \boldsymbol{A}_{k 2} & \cdots & \boldsymbol{A}_{k r}
\end{array}\right]
$$

where the $\boldsymbol{A}_{i j}$ denote matrices, vectors and/or scalars.

**Note (addendum).** Mathematical completion: Well-posedness of a $k \times r$ block-partitioned matrix $\boldsymbol{A} = (\boldsymbol{A}_{ij})_{1 \le i \le k,\, 1 \le j \le r}$ as a single rectangular matrix (`Matrix.fromBlocks` in `Mathlib`; Horn and Johnson (2012, Section 0.7.2)) requires conformal row and column block dimensions: there must exist row counts $m_{1}, \dots, m_{k} \ge 1$ and column counts $n_{1}, \dots, n_{r} \ge 1$ such that every block $\boldsymbol{A}_{ij}$ has exact dimensions $m_{i} \times n_{j}$, yielding total matrix dimensions $(\sum_{i=1}^{k} m_{i}) \times (\sum_{j=1}^{r} n_{j})$ and blockwise transpose $(\boldsymbol{A}^{\prime})_{ji} = \boldsymbol{A}_{ij}^{\prime}$.

**Note.** Section A.1 Notation. Source passage: Appendix_A/Appendix_A.md, lines 97-108; manuscript p. 959.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.2 complex vectors matrices and conjugate transpose)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.1 matrix transpose)

**Statement.**
Scalars, vectors and matrices may contain real or complex numbers as entries. (However, most econometric applications exclusively use real matrices.) If all elements of a vector $\boldsymbol{x}$ are real we say that $\boldsymbol{x}$ is a real vector, and similarly for matrices.

Recall that a complex number can be written as $x=a+b \mathrm{i}$ where where $\mathrm{i}=\sqrt{-1}$ and $a$ and $b$ are real numbers. Similarly, a vector with complex elements can be written as $\boldsymbol{x}=\boldsymbol{a}+\boldsymbol{b} \mathrm{i}$ where $\boldsymbol{a}$ and $\boldsymbol{b}$ are real vectors, and a matrix with complex elements can be written as $\boldsymbol{X}=\boldsymbol{A}+\boldsymbol{B} \mathrm{i}$ where $\boldsymbol{A}$ and $\boldsymbol{B}$ are real matrices.

Recall that the complex conjugate of $x=a+b \mathrm{i}$ is $x^{*}=a-b \mathrm{i}$. For matrices, the analogous concept is the conjugate transpose. The conjugate transpose of $\boldsymbol{X}=\boldsymbol{A}+\boldsymbol{B} \mathrm{i}$ is $\boldsymbol{X}^{*}=\boldsymbol{A}^{\prime}-\boldsymbol{B}^{\prime} \mathrm{i}$. It is obtained by taking the transpose and taking the complex conjugate of each element.

**Note (addendum).** Mathematical completion: For $\boldsymbol{X} = (x_{ij}) \in \mathbb{C}^{k \times r}$, the conjugate transpose (`Matrix.conjTranspose` in `Mathlib`) has $(j, i)$ entry $(\boldsymbol{X}^{*})_{ji} = x_{ij}^{*}$, satisfies $(\boldsymbol{X}^{*})^{*} = \boldsymbol{X}$, $(\boldsymbol{X} + \boldsymbol{Y})^{*} = \boldsymbol{X}^{*} + \boldsymbol{Y}^{*}$, $(c\boldsymbol{X})^{*} = c^{*}\boldsymbol{X}^{*}$ for $c \in \mathbb{C}$, and $(\boldsymbol{XY})^{*} = \boldsymbol{Y}^{*}\boldsymbol{X}^{*}$ for conformable $\boldsymbol{Y} \in \mathbb{C}^{r \times s}$, and reduces to the ordinary transpose $\boldsymbol{X}^{\prime}$ if and only if $\boldsymbol{X}$ is real. On $\mathbb{C}^{k}$, inner products, lengths, and orthogonality must use the Hermitian form $\langle \boldsymbol{x}, \boldsymbol{y} \rangle := \boldsymbol{x}^{*}\boldsymbol{y} = \sum_{j=1}^{k} x_{j}^{*}y_{j}$ (with $\|\boldsymbol{x}\|_{2}^{2} = \boldsymbol{x}^{*}\boldsymbol{x} = \sum_{j=1}^{k} |x_{j}|^{2} > 0$ for $\boldsymbol{x} \ne \boldsymbol{0}$) rather than the unbarred bilinear form $\boldsymbol{x}^{\prime}\boldsymbol{x}$, which can vanish on non-zero complex vectors (e.g., $\boldsymbol{x} = (1, \mathrm{i})^{\prime}$ gives $\boldsymbol{x}^{\prime}\boldsymbol{x} = 1 + \mathrm{i}^{2} = 0$ whereas $\boldsymbol{x}^{*}\boldsymbol{x} = 2$; Horn and Johnson (2012, Section 0.2.5)).

**Note.** Section A.2 Complex Matrices. Source passage: Appendix_A/Appendix_A.md, lines 112-116; manuscript p. 959.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.3 matrix addition)

**Depends on:** Definition (A.1 scalars vectors and matrices)

**Statement.**
If the matrices $\boldsymbol{A}=\left(a_{i j}\right)$ and $\boldsymbol{B}=\left(b_{i j}\right)$ are of the same order, we define the sum

$$
\boldsymbol{A}+\boldsymbol{B}=\left(a_{i j}+b_{i j}\right) .
$$

Matrix addition follows the commutative and associative laws:

$$
\begin{aligned}
\boldsymbol{A}+\boldsymbol{B} & =\boldsymbol{B}+\boldsymbol{A} \\
\boldsymbol{A}+(\boldsymbol{B}+\boldsymbol{C}) & =(\boldsymbol{A}+\boldsymbol{B})+\boldsymbol{C} .
\end{aligned}
$$

**Note.** Section A.3 Matrix Addition. Source passage: Appendix_A/Appendix_A.md, lines 120-133; manuscript p. 960.

---

### Definition (A.4 scalar product vector inner product and orthogonality)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.1 matrix transpose)

**Statement.**
If $\boldsymbol{A}$ is $k \times r$ and $c$ is real, we define their product as

$$
\boldsymbol{A} c=c \boldsymbol{A}=\left(a_{i j} c\right) .
$$

If $\boldsymbol{a}$ and $\boldsymbol{b}$ are both $k \times 1$ then their inner product is

$$
\boldsymbol{a}^{\prime} \boldsymbol{b}=a_{1} b_{1}+a_{2} b_{2}+\cdots+a_{k} b_{k}=\sum_{j=1}^{k} a_{j} b_{j} .
$$

Note that $\boldsymbol{a}^{\prime} \boldsymbol{b}=\boldsymbol{b}^{\prime} \boldsymbol{a}$. We say that two vectors $\boldsymbol{a}$ and $\boldsymbol{b}$ are **orthogonal** if $\boldsymbol{a}^{\prime} \boldsymbol{b}=0$.

**Note.** Section A.4 Matrix Multiplication. Source passage: Appendix_A/Appendix_A.md, lines 137-149; manuscript p. 960.

---

### Definition (A.4 matrix multiplication)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.3 matrix addition), Definition (A.4 scalar product vector inner product and orthogonality)

**Statement.**
If $\boldsymbol{A}$ is $k \times r$ and $\boldsymbol{B}$ is $r \times s$, so that the number of columns of $\boldsymbol{A}$ equals the number of rows of $\boldsymbol{B}$, we say that $\boldsymbol{A}$ and $\boldsymbol{B}$ are **conformable**. In this event the matrix product $\boldsymbol{A} \boldsymbol{B}$ is defined. Writing $\boldsymbol{A}$ as a set of row vectors and $\boldsymbol{B}$ as a set of column vectors (each of length $r$ ), then the matrix product is defined as

$$
\boldsymbol{A} \boldsymbol{B}=\left[\begin{array}{c}
\boldsymbol{a}_{1}^{\prime} \\
\boldsymbol{a}_{2}^{\prime} \\
\vdots \\
\boldsymbol{a}_{k}^{\prime}
\end{array}\right]\left[\begin{array}{llll}
\boldsymbol{b}_{1} & \boldsymbol{b}_{2} & \cdots & \boldsymbol{b}_{s}
\end{array}\right]=\left[\begin{array}{cccc}
\boldsymbol{a}_{1}^{\prime} \boldsymbol{b}_{1} & \boldsymbol{a}_{1}^{\prime} \boldsymbol{b}_{2} & \cdots & \boldsymbol{a}_{1}^{\prime} \boldsymbol{b}_{s} \\
\boldsymbol{a}_{2}^{\prime} \boldsymbol{b}_{1} & \boldsymbol{a}_{2}^{\prime} \boldsymbol{b}_{2} & \cdots & \boldsymbol{a}_{2}^{\prime} \boldsymbol{b}_{s} \\
\vdots & \vdots & & \vdots \\
\boldsymbol{a}_{k}^{\prime} \boldsymbol{b}_{1} & \boldsymbol{a}_{k}^{\prime} \boldsymbol{b}_{2} & \cdots & \boldsymbol{a}_{k}^{\prime} \boldsymbol{b}_{s}
\end{array}\right] .
$$

Matrix multiplication is not commutative: in general $\boldsymbol{A} \boldsymbol{B} \neq \boldsymbol{B} \boldsymbol{A}$. However, it is associative and distributive:

$$
\begin{gathered}
\boldsymbol{A}(\boldsymbol{B} \boldsymbol{C})=(\boldsymbol{A} \boldsymbol{B}) \boldsymbol{C} \\
\boldsymbol{A}(\boldsymbol{B}+\boldsymbol{C})=\boldsymbol{A} \boldsymbol{B}+\boldsymbol{A} \boldsymbol{C} .
\end{gathered}
$$

**Note (addendum).** Mathematical completion: Entrywise, for $\boldsymbol{A} = (a_{i\ell}) \in \mathbb{R}^{k \times r}$ and $\boldsymbol{B} = (b_{\ell j}) \in \mathbb{R}^{r \times s}$, $(\boldsymbol{AB})_{ij} = \sum_{\ell=1}^{r} a_{i\ell}b_{\ell j}$ ($1 \le i \le k, 1 \le j \le s$; `Matrix.mul_apply` in `Mathlib`). Exact conformability and proofs of the stated and companion ring laws: (1) *Associativity* (`Matrix.mul_assoc`): for $\boldsymbol{A} \in \mathbb{R}^{k \times r}$, $\boldsymbol{B} \in \mathbb{R}^{r \times s}$, and $\boldsymbol{C} \in \mathbb{R}^{s \times m}$, exchanging the two finite sums gives $(\boldsymbol{A}(\boldsymbol{BC}))_{it} = \sum_{\ell=1}^{r} a_{i\ell}(\sum_{j=1}^{s} b_{\ell j}c_{jt}) = \sum_{j=1}^{s}(\sum_{\ell=1}^{r} a_{i\ell}b_{\ell j})c_{jt} = ((\boldsymbol{AB})\boldsymbol{C})_{it}$; (2) *Left and right distributivity* (`Matrix.mul_add`, `Matrix.add_mul`): for $\boldsymbol{A} \in \mathbb{R}^{k \times r}$ and $\boldsymbol{B}, \boldsymbol{C} \in \mathbb{R}^{r \times s}$, $(\boldsymbol{A}(\boldsymbol{B} + \boldsymbol{C}))_{ij} = \sum_{\ell=1}^{r} a_{i\ell}(b_{\ell j} + c_{\ell j}) = (\boldsymbol{AB})_{ij} + (\boldsymbol{AC})_{ij}$, and similarly $(\boldsymbol{D} + \boldsymbol{E})\boldsymbol{B} = \boldsymbol{DB} + \boldsymbol{EB}$ for $\boldsymbol{D}, \boldsymbol{E} \in \mathbb{R}^{k \times r}$; (3) *Reverse-order transpose* (`Matrix.transpose_mul`, used throughout Appendix A): $((\boldsymbol{AB})^{\prime})_{ji} = (\boldsymbol{AB})_{ij} = \sum_{\ell=1}^{r} a_{i\ell}b_{\ell j} = \sum_{\ell=1}^{r} (\boldsymbol{B}^{\prime})_{j\ell}(\boldsymbol{A}^{\prime})_{\ell i} = (\boldsymbol{B}^{\prime}\boldsymbol{A}^{\prime})_{ji}$, so $(\boldsymbol{AB})^{\prime} = \boldsymbol{B}^{\prime}\boldsymbol{A}^{\prime}$. Non-commutativity holds even for square $2 \times 2$ matrices: $\bigl[\begin{smallmatrix}1 & 1\\ 0 & 1\end{smallmatrix}\bigr]\bigl[\begin{smallmatrix}1 & 0\\ 1 & 1\end{smallmatrix}\bigr] = \bigl[\begin{smallmatrix}2 & 1\\ 1 & 1\end{smallmatrix}\bigr] \ne \bigl[\begin{smallmatrix}1 & 1\\ 1 & 2\end{smallmatrix}\bigr] = \bigl[\begin{smallmatrix}1 & 0\\ 1 & 1\end{smallmatrix}\bigr]\bigl[\begin{smallmatrix}1 & 1\\ 0 & 1\end{smallmatrix}\bigr]$.

**Note.** Section A.4 Matrix Multiplication. Source passage: Appendix_A/Appendix_A.md, lines 151-176; manuscript p. 960.

---

### Definition (A.4 partitioned matrix multiplication)

**Depends on:** Definition (A.1 identity matrix), Definition (A.1 partitioned matrix), Definition (A.4 matrix multiplication)

**Statement.**
An alternative way to write the matrix product is to use matrix partitions. For example,

$$
\boldsymbol{A} \boldsymbol{B}=\left[\begin{array}{ll}
\boldsymbol{A}_{11} & \boldsymbol{A}_{12} \\
\boldsymbol{A}_{21} & \boldsymbol{A}_{22}
\end{array}\right]\left[\begin{array}{ll}
\boldsymbol{B}_{11} & \boldsymbol{B}_{12} \\
\boldsymbol{B}_{21} & \boldsymbol{B}_{22}
\end{array}\right]=\left[\begin{array}{ll}
\boldsymbol{A}_{11} \boldsymbol{B}_{11}+\boldsymbol{A}_{12} \boldsymbol{B}_{21} & \boldsymbol{A}_{11} \boldsymbol{B}_{12}+\boldsymbol{A}_{12} \boldsymbol{B}_{22} \\
\boldsymbol{A}_{21} \boldsymbol{B}_{11}+\boldsymbol{A}_{22} \boldsymbol{B}_{21} & \boldsymbol{A}_{21} \boldsymbol{B}_{12}+\boldsymbol{A}_{22} \boldsymbol{B}_{22}
\end{array}\right] .
$$

As another example,

$$
\begin{aligned}
\boldsymbol{A B} & =\left[\begin{array}{llll}
\boldsymbol{A}_{1} & \boldsymbol{A}_{2} & \cdots & \boldsymbol{A}_{r}
\end{array}\right]\left[\begin{array}{c}
\boldsymbol{B}_{1} \\
\boldsymbol{B}_{2} \\
\vdots \\
\boldsymbol{B}_{r}
\end{array}\right] \\
& =\boldsymbol{A}_{1} \boldsymbol{B}_{1}+\boldsymbol{A}_{2} \boldsymbol{B}_{2}+\cdots+\boldsymbol{A}_{r} \boldsymbol{B}_{r} \\
& =\sum_{j=1}^{r} \boldsymbol{A}_{j} \boldsymbol{B}_{j} .
\end{aligned}
$$

An important property of the identity matrix is that if $\boldsymbol{A}$ is $k \times r$ then $\boldsymbol{A} \boldsymbol{I}_{r}=\boldsymbol{A}$ and $\boldsymbol{I}_{k} \boldsymbol{A}=\boldsymbol{A}$.

**Note (addendum).** Mathematical completion: Partitioned multiplication $(\boldsymbol{AB})_{it} = \sum_{\ell=1}^{q} \boldsymbol{A}_{i\ell}\boldsymbol{B}_{\ell t}$ requires *conformal block partitioning* (`Matrix.fromBlocks_multiply` in `Mathlib`; Horn and Johnson (2012, Section 0.7.2)): if $\boldsymbol{A} = (\boldsymbol{A}_{i\ell})$ has block dimensions $(m_{1}, \dots, m_{p}) \times (r_{1}, \dots, r_{q})$ and $\boldsymbol{B} = (\boldsymbol{B}_{\ell t})$ has block dimensions $(r_{1}^{\prime}, \dots, r_{q^{\prime}}^{\prime}) \times (s_{1}, \dots, s_{u})$, then not only must the total inner dimension match ($\sum_{\ell=1}^{q} r_{\ell} = \sum_{\ell=1}^{q^{\prime}} r_{\ell}^{\prime}$), but the intermediate block partition must agree block-by-block ($q = q^{\prime}$ and $r_{\ell} = r_{\ell}^{\prime}$ for every $\ell = 1, \dots, q$) so each product $\boldsymbol{A}_{i\ell}\boldsymbol{B}_{\ell t} \in \mathbb{R}^{m_{i} \times s_{t}}$ is defined. Splitting the scalar sum $\sum_{\nu=1}^{R} a_{\alpha\nu}b_{\nu\beta}$ along the contiguous index blocks of lengths $r_{1}, \dots, r_{q}$ then yields the block formula directly.

**Note.** Section A.4 Matrix Multiplication. Source passage: Appendix_A/Appendix_A.md, lines 178-210; manuscript p. 960-961.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.4 orthogonal and orthonormal matrices)

**Depends on:** Definition (A.1 identity matrix), Definition (A.4 matrix multiplication)

**Statement.**
We say two matrices $\boldsymbol{A}$ and $\boldsymbol{B}$ are **orthogonal** if $\boldsymbol{A}^{\prime} \boldsymbol{B}=0$. This means that all columns of $\boldsymbol{A}$ are orthogonal with all columns of $\boldsymbol{B}$.

The $k \times r$ matrix $\boldsymbol{H}, r \leq k$, is called **orthonormal** if $\boldsymbol{H}^{\prime} \boldsymbol{H}=\boldsymbol{I}_{r}$. This means that the columns of $\boldsymbol{H}$ are mutually orthogonal and each column is normalized to have unit length.

**Note (addendum).** Mathematical completion: Note the standard rectangular-versus-square distinction: in linear algebra and `Mathlib` (`Matrix.orthogonalGroup`), an *orthogonal matrix* is square ($r = k$) with $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{k}$ (which then also satisfies $\boldsymbol{HH}^{\prime} = \boldsymbol{I}_{k}$), whereas a rectangular $k \times r$ matrix $\boldsymbol{H}$ with $r < k$ and $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{r}$ is *semi-orthogonal* (has orthonormal columns, defining a linear isometry $\mathbb{R}^{r} \hookrightarrow \mathbb{R}^{k}$). When $r < k$, $\boldsymbol{HH}^{\prime} \in \mathbb{R}^{k \times k}$ is **not** $\boldsymbol{I}_{k}$ (since $\operatorname{rank}(\boldsymbol{HH}^{\prime}) = r < k$; e.g., $\boldsymbol{H} = (1, 0)^{\prime}$ gives $\boldsymbol{H}^{\prime}\boldsymbol{H} = 1$ while $\boldsymbol{HH}^{\prime} = \operatorname{diag}(1, 0) \ne \boldsymbol{I}_{2}$), but is instead the symmetric idempotent orthogonal projector onto $\operatorname{col}(\boldsymbol{H})$.

**Note.** Section A.4 Matrix Multiplication. Source passage: Appendix_A/Appendix_A.md, lines 212-214; manuscript p. 961.

---

### Definition (A.5 trace)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.1 identity matrix), Definition (A.3 matrix addition), Definition (A.4 scalar product vector inner product and orthogonality)

**Statement.**
The **trace** of a $k \times k$ square matrix $\boldsymbol{A}$ is the sum of its diagonal elements

$$
\operatorname{tr}(\boldsymbol{A})=\sum_{i=1}^{k} a_{i i} .
$$

Some straightforward properties for square matrices $\boldsymbol{A}$ and $\boldsymbol{B}$ and real $c$ are

$$
\begin{aligned}
\operatorname{tr}(c \boldsymbol{A}) & =c \operatorname{tr}(\boldsymbol{A}) \\
\operatorname{tr}\left(\boldsymbol{A}^{\prime}\right) & =\operatorname{tr}(\boldsymbol{A}) \\
\operatorname{tr}(\boldsymbol{A}+\boldsymbol{B}) & =\operatorname{tr}(\boldsymbol{A})+\operatorname{tr}(\boldsymbol{B}) \\
\operatorname{tr}\left(\boldsymbol{I}_{k}\right) & =k .
\end{aligned}
$$

**Note (addendum).** Mathematical completion: For $\boldsymbol{A} = (a_{ij}), \boldsymbol{B} = (b_{ij}) \in \mathbb{R}^{k \times k}$ and $c \in \mathbb{R}$ (`Matrix.trace` in `Mathlib`; note $\operatorname{tr}(\boldsymbol{A} + \boldsymbol{B})$ requires $\boldsymbol{A}$ and $\boldsymbol{B}$ to share the same square dimension $k \times k$), the four listed identities follow directly from finite-sum linearity and diagonal invariance under transposition: $\operatorname{tr}(c\boldsymbol{A}) = \sum_{i=1}^{k} (ca_{ii}) = c\sum_{i=1}^{k} a_{ii} = c\operatorname{tr}(\boldsymbol{A})$, $\operatorname{tr}(\boldsymbol{A}^{\prime}) = \sum_{i=1}^{k} (\boldsymbol{A}^{\prime})_{ii} = \sum_{i=1}^{k} a_{ii} = \operatorname{tr}(\boldsymbol{A})$, $\operatorname{tr}(\boldsymbol{A} + \boldsymbol{B}) = \sum_{i=1}^{k} (a_{ii} + b_{ii}) = \operatorname{tr}(\boldsymbol{A}) + \operatorname{tr}(\boldsymbol{B})$, and $\operatorname{tr}(\boldsymbol{I}_{k}) = \sum_{i=1}^{k} 1 = k$.

**Note.** Section A.5 Trace. Source passage: Appendix_A/Appendix_A.md, lines 218-233; manuscript p. 961.

---

### Result (A.5 trace of a matrix product)

**Depends on:** Definition (A.4 matrix multiplication), Definition (A.5 trace)

**Regime.** Deterministic; conformable k x r matrix A and r x k matrix B.

**Delivers.** Cyclic invariance of the trace of a two-matrix product: tr(AB) = tr(BA).

**Statement.**
Also, for $k \times r \boldsymbol{A}$ and $r \times k \boldsymbol{B}$ we have

$$
\operatorname{tr}(\boldsymbol{A} \boldsymbol{B})=\operatorname{tr}(\boldsymbol{B} \boldsymbol{A}) . \tag{A.1}
$$

**Proof.**
Indeed,

$$
\begin{aligned}
\operatorname{tr}(\boldsymbol{A B}) & =\operatorname{tr}\left[\begin{array}{cccc}
\boldsymbol{a}_{1}^{\prime} \boldsymbol{b}_{1} & \boldsymbol{a}_{1}^{\prime} \boldsymbol{b}_{2} & \cdots & \boldsymbol{a}_{1}^{\prime} \boldsymbol{b}_{k} \\
\boldsymbol{a}_{2}^{\prime} \boldsymbol{b}_{1} & \boldsymbol{a}_{2}^{\prime} \boldsymbol{b}_{2} & \cdots & \boldsymbol{a}_{2}^{\prime} \boldsymbol{b}_{k} \\
\vdots & \vdots & & \vdots \\
\boldsymbol{a}_{k}^{\prime} \boldsymbol{b}_{1} & \boldsymbol{a}_{k}^{\prime} \boldsymbol{b}_{2} & \cdots & \boldsymbol{a}_{k}^{\prime} \boldsymbol{b}_{k}
\end{array}\right] \\
& =\sum_{i=1}^{k} \boldsymbol{a}_{i}^{\prime} \boldsymbol{b}_{i} \\
& =\sum_{i=1}^{k} \boldsymbol{b}_{i}^{\prime} \boldsymbol{a}_{i} \\
& =\operatorname{tr}(\boldsymbol{B} \boldsymbol{A}) .
\end{aligned}
$$

**Note (addendum).** Mathematical completion (valid proof of (A.1) and multi-factor cyclic invariance): Assume $k, r \ge 1$, $\boldsymbol{A} = (a_{i\ell}) \in \mathbb{R}^{k \times r}$, and $\boldsymbol{B} = (b_{\ell i}) \in \mathbb{R}^{r \times k}$ (`Matrix.trace_mul_comm` in `Mathlib`). In the printed derivation, $\boldsymbol{a}_{1}^{\prime}, \dots, \boldsymbol{a}_{k}^{\prime} \in \mathbb{R}^{1 \times r}$ are the $k$ rows of $\boldsymbol{A}$ and $\boldsymbol{b}_{1}, \dots, \boldsymbol{b}_{k} \in \mathbb{R}^{r \times 1}$ are the $k$ columns of $\boldsymbol{B}$, so $\boldsymbol{BA} \in \mathbb{R}^{r \times r}$ has dimension $r \times r$ (not $k \times k$) and its $(\ell, \ell)$ diagonal entry is $\sum_{i=1}^{k} b_{\ell i}a_{i\ell}$ rather than $\boldsymbol{b}_{i}^{\prime}\boldsymbol{a}_{i}$; bridging the final equality explicitly via interchange of finite sums gives $\operatorname{tr}(\boldsymbol{AB}) = \sum_{i=1}^{k} \boldsymbol{a}_{i}^{\prime}\boldsymbol{b}_{i} = \sum_{i=1}^{k}\sum_{\ell=1}^{r} a_{i\ell}b_{\ell i} = \sum_{\ell=1}^{r}\sum_{i=1}^{k} b_{\ell i}a_{i\ell} = \sum_{\ell=1}^{r} (\boldsymbol{BA})_{\ell\ell} = \operatorname{tr}(\boldsymbol{BA})$. Iterating (A.1) yields cyclic invariance $\operatorname{tr}(\boldsymbol{ABC}) = \operatorname{tr}(\boldsymbol{A}(\boldsymbol{BC})) = \operatorname{tr}((\boldsymbol{BC})\boldsymbol{A}) = \operatorname{tr}(\boldsymbol{CAB})$ for conformable $\boldsymbol{A} \in \mathbb{R}^{k \times r}, \boldsymbol{B} \in \mathbb{R}^{r \times s}, \boldsymbol{C} \in \mathbb{R}^{s \times k}$, whereas non-cyclic permutations fail in general: for $\boldsymbol{A} = \bigl[\begin{smallmatrix}0 & 1\\ 0 & 0\end{smallmatrix}\bigr]$, $\boldsymbol{B} = \bigl[\begin{smallmatrix}0 & 0\\ 1 & 0\end{smallmatrix}\bigr]$, and $\boldsymbol{C} = \bigl[\begin{smallmatrix}1 & 0\\ 0 & 0\end{smallmatrix}\bigr]$, $\operatorname{tr}(\boldsymbol{ABC}) = 1 \ne 0 = \operatorname{tr}(\boldsymbol{ACB})$.

**Note.** The derivation ('Indeed, ...') immediately follows (A.1). Section A.5 Trace. Source passage: Appendix_A/Appendix_A.md, lines 235-239; proof lines 241-255; manuscript p. 961.

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L36-L42)

---

### Definition (A.6 matrix rank nonsingularity and inverse)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.1 identity matrix), Definition (A.4 matrix multiplication)

**Statement.**
The rank of the $k \times r$ matrix $(r \leq k)$

$$
\boldsymbol{A}=\left[\begin{array}{llll}
\boldsymbol{a}_{1} & \boldsymbol{a}_{2} & \cdots & \boldsymbol{a}_{r}
\end{array}\right]
$$

is the number of linearly independent columns $\boldsymbol{a}_{j}$ and is written as $\operatorname{rank}(\boldsymbol{A})$. We say that $\boldsymbol{A}$ has full rank if $\operatorname{rank}(\boldsymbol{A})=r$.

A square $k \times k$ matrix $\boldsymbol{A}$ is said to be **nonsingular** if it is has full rank, e.g. $\operatorname{rank}(\boldsymbol{A})=k$. This means that there is no $k \times 1 \boldsymbol{c} \neq 0$ such that $\boldsymbol{A} \boldsymbol{c}=0$.

If a square $k \times k$ matrix $\boldsymbol{A}$ is nonsingular then there exists a unique matrix $k \times k$ matrix $\boldsymbol{A}^{-1}$ called the **inverse** of $\boldsymbol{A}$ which satisfies

$$
\boldsymbol{A} \boldsymbol{A}^{-1}=\boldsymbol{A}^{-1} \boldsymbol{A}=\boldsymbol{I}_{k} .
$$

**Note (addendum).** Mathematical completion: Three foundational completions (`Matrix.rank` in `Mathlib`; Horn and Johnson (2012, Section 0.4) and Magnus and Neudecker (2019, Theorem 1.1)): (1) *Arbitrary rectangular dimensions*: Dropping the restriction $r \le k$, for any $\boldsymbol{A} \in \mathbb{R}^{k \times r}$, column rank equals row rank ($\dim\operatorname{col}(\boldsymbol{A}) = \dim\operatorname{row}(\boldsymbol{A}) = \operatorname{rank}(\boldsymbol{A}^{\prime}) \le \min(k, r)$): if $m := \dim\operatorname{col}(\boldsymbol{A})$ has basis columns in $\boldsymbol{F} \in \mathbb{R}^{k \times m}$, then $\boldsymbol{A} = \boldsymbol{FG}$ for some $\boldsymbol{G} \in \mathbb{R}^{m \times r}$, so $\operatorname{row}(\boldsymbol{A})$ is spanned by the $m$ rows of $\boldsymbol{G}$ ($\dim\operatorname{row}(\boldsymbol{A}) \le m$), and applying the same argument to $\boldsymbol{A}^{\prime}$ gives equality; 'full rank' in general means $\operatorname{rank}(\boldsymbol{A}) = \min(k, r)$ (full column rank $r$ when $r \le k$, full row rank $k$ when $k \le r$). (2) *Sylvester, Frobenius, and Gram rank relations*: Restricting $L_{\boldsymbol{A}} : \mathbb{R}^{r} \to \mathbb{R}^{k}$ to $\operatorname{col}(\boldsymbol{B})$ ($\boldsymbol{B} \in \mathbb{R}^{r \times s}$) gives $\operatorname{rank}(\boldsymbol{B}) - \operatorname{rank}(\boldsymbol{AB}) = \dim(\ker(\boldsymbol{A}) \cap \operatorname{col}(\boldsymbol{B})) \le \dim\ker(\boldsymbol{A}) = r - \operatorname{rank}(\boldsymbol{A})$, yielding $\operatorname{rank}(\boldsymbol{A}) + \operatorname{rank}(\boldsymbol{B}) - r \le \operatorname{rank}(\boldsymbol{AB}) \le \min(\operatorname{rank}(\boldsymbol{A}), \operatorname{rank}(\boldsymbol{B}))$ (Sylvester's rank inequality; Horn and Johnson (2012, Section 0.4.5)) and, via $\ker(\boldsymbol{A}) \cap \operatorname{col}(\boldsymbol{BC}) \subseteq \ker(\boldsymbol{A}) \cap \operatorname{col}(\boldsymbol{B})$, Frobenius's inequality $\operatorname{rank}(\boldsymbol{AB}) + \operatorname{rank}(\boldsymbol{BC}) \le \operatorname{rank}(\boldsymbol{B}) + \operatorname{rank}(\boldsymbol{ABC})$; moreover, over $\mathbb{R}$, $\boldsymbol{A}^{\prime}\boldsymbol{Ax} = \boldsymbol{0} \implies \|\boldsymbol{Ax}\|^{2} = \boldsymbol{x}^{\prime}\boldsymbol{A}^{\prime}\boldsymbol{Ax} = 0 \implies \boldsymbol{Ax} = \boldsymbol{0}$, so $\ker(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \ker(\boldsymbol{A})$ and $\operatorname{rank}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \operatorname{rank}(\boldsymbol{A}) = \operatorname{rank}(\boldsymbol{AA}^{\prime})$. (3) *Existence and uniqueness of $\boldsymbol{A}^{-1}$*: For $\boldsymbol{A} \in \mathbb{R}^{k \times k}$, rank-nullity $k = \operatorname{rank}(\boldsymbol{A}) + \dim\ker(\boldsymbol{A})$ implies $\operatorname{rank}(\boldsymbol{A}) = k \iff \ker(\boldsymbol{A}) = \{\boldsymbol{0}\} \iff \operatorname{col}(\boldsymbol{A}) = \mathbb{R}^{k}$. Thus for each standard basis vector $\boldsymbol{e}_{j} \in \mathbb{R}^{k}$ there exists a unique $\boldsymbol{b}_{j} \in \mathbb{R}^{k}$ with $\boldsymbol{Ab}_{j} = \boldsymbol{e}_{j}$; setting $\boldsymbol{B} := [\boldsymbol{b}_{1} \cdots \boldsymbol{b}_{k}]$ gives $\boldsymbol{AB} = \boldsymbol{I}_{k}$, whence $\boldsymbol{A}(\boldsymbol{BA} - \boldsymbol{I}_{k}) = (\boldsymbol{AB})\boldsymbol{A} - \boldsymbol{A} = \boldsymbol{0}$ and $\ker(\boldsymbol{A}) = \{\boldsymbol{0}\}$ force $\boldsymbol{BA} = \boldsymbol{I}_{k}$. If $\boldsymbol{C}$ also satisfies $\boldsymbol{AC} = \boldsymbol{CA} = \boldsymbol{I}_{k}$, then $\boldsymbol{C} = (\boldsymbol{BA})\boldsymbol{C} = \boldsymbol{B}(\boldsymbol{AC}) = \boldsymbol{B}$.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 259-275; manuscript p. 961.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Result (A.6 basic properties of matrix inverses)

**Depends on:** Definition (A.4 orthogonal and orthonormal matrices), Definition (A.6 matrix rank nonsingularity and inverse)

**Regime.** Deterministic; nonsingular square matrices A and C (with A + C and A^{-1} + C^{-1} nonsingular where inverted) and k x k orthonormal matrix H.

**Delivers.** Algebraic identities for inverses of transposes, products, sums, and square orthonormal matrices.

**Statement.**
For non-singular $\boldsymbol{A}$ and $\boldsymbol{C}$ some important properties include

$$
\begin{aligned}
\boldsymbol{A} \boldsymbol{A}^{-1} & =\boldsymbol{A}^{-1} \boldsymbol{A}=\boldsymbol{I}_{k} \\
\left(\boldsymbol{A}^{-1}\right)^{\prime} & =\left(\boldsymbol{A}^{\prime}\right)^{-1} \\
(\boldsymbol{A} \boldsymbol{C})^{-1} & =\boldsymbol{C}^{-1} \boldsymbol{A}^{-1} \\
(\boldsymbol{A}+\boldsymbol{C})^{-1} & =\boldsymbol{A}^{-1}\left(\boldsymbol{A}^{-1}+\boldsymbol{C}^{-1}\right)^{-1} \boldsymbol{C}^{-1} \\
\boldsymbol{A}^{-1}-(\boldsymbol{A}+\boldsymbol{C})^{-1} & =\boldsymbol{A}^{-1}\left(\boldsymbol{A}^{-1}+\boldsymbol{C}^{-1}\right)^{-1} \boldsymbol{A}^{-1} .
\end{aligned}
$$

If a $k \times k$ matrix $\boldsymbol{H}$ is orthonormal (so that $\boldsymbol{H}^{\prime} \boldsymbol{H}=\boldsymbol{I}_{k}$ ) then $\boldsymbol{H}$ is nonsingular and $\boldsymbol{H}^{-1}=\boldsymbol{H}^{\prime}$. Furthermore, $\boldsymbol{H} \boldsymbol{H}^{\prime}=\boldsymbol{I}_{k}$ and $\boldsymbol{H}^{\prime-1}=\boldsymbol{H}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of matrix inverse identities): Assume $k \ge 1$ and nonsingular $\boldsymbol{A}, \boldsymbol{C} \in \mathbb{R}^{k \times k}$, and in the fourth and fifth lines additionally assume $\boldsymbol{A} + \boldsymbol{C}$ is nonsingular (essential: for $\boldsymbol{A} = \boldsymbol{I}_{k}$ and $\boldsymbol{C} = -\boldsymbol{I}_{k}$, both $\boldsymbol{A}$ and $\boldsymbol{C}$ are nonsingular, yet $\boldsymbol{A} + \boldsymbol{C} = \boldsymbol{0}$ and $\boldsymbol{A}^{-1} + \boldsymbol{C}^{-1} = \boldsymbol{0}$ are singular). *Proof* (by uniqueness of two-sided inverses in `Definition (A.6 matrix rank nonsingularity and inverse)`): (1) $\boldsymbol{AA}^{-1} = \boldsymbol{A}^{-1}\boldsymbol{A} = \boldsymbol{I}_{k}$ holds by definition. (2) Applying $(\boldsymbol{XY})^{\prime} = \boldsymbol{Y}^{\prime}\boldsymbol{X}^{\prime}$ (`Definition (A.4 matrix multiplication)`) to $\boldsymbol{AA}^{-1} = \boldsymbol{I}_{k}$ and $\boldsymbol{A}^{-1}\boldsymbol{A} = \boldsymbol{I}_{k}$ gives $(\boldsymbol{A}^{-1})^{\prime}\boldsymbol{A}^{\prime} = \boldsymbol{I}_{k}$ and $\boldsymbol{A}^{\prime}(\boldsymbol{A}^{-1})^{\prime} = \boldsymbol{I}_{k}$, so $(\boldsymbol{A}^{\prime})^{-1} = (\boldsymbol{A}^{-1})^{\prime}$. (3) $(\boldsymbol{AC})(\boldsymbol{C}^{-1}\boldsymbol{A}^{-1}) = \boldsymbol{A}(\boldsymbol{CC}^{-1})\boldsymbol{A}^{-1} = \boldsymbol{AA}^{-1} = \boldsymbol{I}_{k}$ and $(\boldsymbol{C}^{-1}\boldsymbol{A}^{-1})(\boldsymbol{AC}) = \boldsymbol{I}_{k}$, so $(\boldsymbol{AC})^{-1} = \boldsymbol{C}^{-1}\boldsymbol{A}^{-1}$. (4) Factor $\boldsymbol{A} + \boldsymbol{C} = \boldsymbol{C}(\boldsymbol{A}^{-1} + \boldsymbol{C}^{-1})\boldsymbol{A}$: since $\boldsymbol{A}$ and $\boldsymbol{C}$ are nonsingular, $\boldsymbol{A} + \boldsymbol{C}$ is nonsingular if and only if $\boldsymbol{A}^{-1} + \boldsymbol{C}^{-1}$ is nonsingular, in which case iterating (3) yields $(\boldsymbol{A} + \boldsymbol{C})^{-1} = \boldsymbol{A}^{-1}(\boldsymbol{A}^{-1} + \boldsymbol{C}^{-1})^{-1}\boldsymbol{C}^{-1}$ (and symmetrically $\boldsymbol{C}^{-1}(\boldsymbol{A}^{-1} + \boldsymbol{C}^{-1})^{-1}\boldsymbol{A}^{-1}$ from $\boldsymbol{A} + \boldsymbol{C} = \boldsymbol{A}(\boldsymbol{A}^{-1} + \boldsymbol{C}^{-1})\boldsymbol{C}$; Searle / Hua identity). (5) Using (4), $\boldsymbol{A}^{-1} - (\boldsymbol{A} + \boldsymbol{C})^{-1} = \boldsymbol{A}^{-1}(\boldsymbol{A}^{-1} + \boldsymbol{C}^{-1})^{-1}[(\boldsymbol{A}^{-1} + \boldsymbol{C}^{-1}) - \boldsymbol{C}^{-1}] = \boldsymbol{A}^{-1}(\boldsymbol{A}^{-1} + \boldsymbol{C}^{-1})^{-1}\boldsymbol{A}^{-1}$. (6) If $\boldsymbol{H} \in \mathbb{R}^{k \times k}$ satisfies $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{k}$, then $\boldsymbol{Hc} = \boldsymbol{0} \implies \boldsymbol{c} = \boldsymbol{H}^{\prime}\boldsymbol{Hc} = \boldsymbol{0}$, so $\operatorname{rank}(\boldsymbol{H}) = k$ and $\boldsymbol{H}^{-1}$ exists; right-multiplying $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{k}$ by $\boldsymbol{H}^{-1}$ gives $\boldsymbol{H}^{\prime} = \boldsymbol{H}^{-1}$, whence $\boldsymbol{HH}^{\prime} = \boldsymbol{HH}^{-1} = \boldsymbol{I}_{k}$ and $(\boldsymbol{H}^{\prime})^{-1} = (\boldsymbol{H}^{-1})^{-1} = \boldsymbol{H}$.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 277-289; manuscript p. 962.

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L135-L152). Also: [`result_A_6_add_inv_identities_iff`](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L89-L106)

---

### Result (A.6 Woodbury matrix identity)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse)

**Regime.** Deterministic; nonsingular matrix A and conformable matrices B, C, D such that A + BCD and C + CDA^{-1}BC are nonsingular.

**Delivers.** Woodbury matrix identity for (A + BCD)^{-1}.

**Statement.**
Another useful result for non-singular $\boldsymbol{A}$ is known as the **Woodbury matrix identity**

$$
(\boldsymbol{A}+\boldsymbol{B} \boldsymbol{C} \boldsymbol{D})^{-1}=\boldsymbol{A}^{-1}-\boldsymbol{A}^{-1} \boldsymbol{B} \boldsymbol{C}\left(\boldsymbol{C}+\boldsymbol{C} \boldsymbol{D} \boldsymbol{A}^{-1} \boldsymbol{B} \boldsymbol{C}\right)^{-1} \boldsymbol{C} \boldsymbol{D} \boldsymbol{A}^{-1} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (exact invertibility hypotheses and omitted proof of Woodbury identity): Let $\boldsymbol{A} \in \mathbb{R}^{k \times k}$ be nonsingular, $\boldsymbol{B} \in \mathbb{R}^{k \times m}$, $\boldsymbol{C} \in \mathbb{R}^{m \times m}$, and $\boldsymbol{D} \in \mathbb{R}^{m \times k}$ ($k, m \ge 1$; Horn and Johnson (2012, Section 0.7.4)). Because $\boldsymbol{M} := \boldsymbol{C} + \boldsymbol{CDA}^{-1}\boldsymbol{BC} = \boldsymbol{C}(\boldsymbol{I}_{m} + \boldsymbol{DA}^{-1}\boldsymbol{BC})$, nonsingularity of the printed middle factor $\boldsymbol{M}$ requires **both** $\boldsymbol{C}$ and $\boldsymbol{I}_{m} + \boldsymbol{DA}^{-1}\boldsymbol{BC}$ (equivalently $\boldsymbol{C}^{-1} + \boldsymbol{DA}^{-1}\boldsymbol{B}$, since $\boldsymbol{M} = \boldsymbol{C}(\boldsymbol{C}^{-1} + \boldsymbol{DA}^{-1}\boldsymbol{B})\boldsymbol{C}$) to be nonsingular (if $\boldsymbol{C} = \boldsymbol{0}_{m \times m}$, $\boldsymbol{A} + \boldsymbol{BCD} = \boldsymbol{A}$ is invertible while $\boldsymbol{M} = \boldsymbol{0}$ is singular; if $k = m = 1, A = 1, B = 1, C = -1, D = 1$, then $C^{-1} + DA^{-1}B = 0$ and $A + BCD = 0$ is singular). Conversely, once $\boldsymbol{A}$ and $\boldsymbol{M}$ are nonsingular, $\boldsymbol{A} + \boldsymbol{BCD}$ is automatically nonsingular and equals $\boldsymbol{R}^{-1}$ where $\boldsymbol{R} := \boldsymbol{A}^{-1} - \boldsymbol{A}^{-1}\boldsymbol{BCM}^{-1}\boldsymbol{CDA}^{-1}$. *Proof*: Direct multiplication using $\boldsymbol{C} + \boldsymbol{CDA}^{-1}\boldsymbol{BC} = \boldsymbol{M}$ gives $(\boldsymbol{A} + \boldsymbol{BCD})\boldsymbol{R} = \boldsymbol{I}_{k} + \boldsymbol{BCDA}^{-1} - \boldsymbol{BCM}^{-1}\boldsymbol{CDA}^{-1} - \boldsymbol{BCDA}^{-1}\boldsymbol{BCM}^{-1}\boldsymbol{CDA}^{-1} = \boldsymbol{I}_{k} + \boldsymbol{BCDA}^{-1} - \boldsymbol{B}(\boldsymbol{C} + \boldsymbol{CDA}^{-1}\boldsymbol{BC})\boldsymbol{M}^{-1}\boldsymbol{CDA}^{-1} = \boldsymbol{I}_{k} + \boldsymbol{BCDA}^{-1} - \boldsymbol{BCDA}^{-1} = \boldsymbol{I}_{k}$, and symmetrically $\boldsymbol{R}(\boldsymbol{A} + \boldsymbol{BCD}) = \boldsymbol{I}_{k} + \boldsymbol{A}^{-1}\boldsymbol{BCD} - \boldsymbol{A}^{-1}\boldsymbol{BCM}^{-1}(\boldsymbol{C} + \boldsymbol{CDA}^{-1}\boldsymbol{BC})\boldsymbol{D} = \boldsymbol{I}_{k}$. Cancelling $\boldsymbol{C}$ via $\boldsymbol{CM}^{-1}\boldsymbol{C} = (\boldsymbol{C}^{-1} + \boldsymbol{DA}^{-1}\boldsymbol{B})^{-1}$ recovers the standard Sherman–Morrison–Woodbury form $(\boldsymbol{A} + \boldsymbol{BCD})^{-1} = \boldsymbol{A}^{-1} - \boldsymbol{A}^{-1}\boldsymbol{B}(\boldsymbol{C}^{-1} + \boldsymbol{DA}^{-1}\boldsymbol{B})^{-1}\boldsymbol{DA}^{-1}$, and setting $\boldsymbol{C} = \boldsymbol{I}_{m}$ gives the push-through form $(\boldsymbol{A} + \boldsymbol{BD})^{-1} = \boldsymbol{A}^{-1} - \boldsymbol{A}^{-1}\boldsymbol{B}(\boldsymbol{I}_{m} + \boldsymbol{DA}^{-1}\boldsymbol{B})^{-1}\boldsymbol{DA}^{-1}$ requiring only $\boldsymbol{I}_{m} + \boldsymbol{DA}^{-1}\boldsymbol{B}$ nonsingular.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 291-295; manuscript p. 962.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L156-L165). Also: [`result_A_6_woodbury_matrix_identity_isUnit`](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L167-L189)

---

### Result (A.6 Sherman-Morrison formula)

**Depends on:** Result (A.6 Woodbury matrix identity)

**Regime.** Deterministic; nonsingular k x k matrix A and k x 1 vector b such that 1 + b'A^{-1}b != 0 (or 1 - b'A^{-1}b != 0).

**Delivers.** Rank-one update inverse formulas for (A + bb')^{-1} and (A - bb')^{-1} in (A.2).

**Statement.**
In particular, for $\boldsymbol{C}=1, \boldsymbol{B}=\boldsymbol{b}$, and $\boldsymbol{D}=\boldsymbol{b}^{\prime}$ for vector $\boldsymbol{b}$, we find the **Sherman–Morrison formula**

$$
\left(\boldsymbol{A}+\boldsymbol{b} \boldsymbol{b}^{\prime}\right)^{-1}=\boldsymbol{A}^{-1}-\left(1+\boldsymbol{b}^{\prime} \boldsymbol{A}^{-1} \boldsymbol{b}\right)^{-1} \boldsymbol{A}^{-1} \boldsymbol{b} \boldsymbol{b}^{\prime} \boldsymbol{A}^{-1}
$$

and similarly using $\boldsymbol{C}=-1$

$$
\left(\boldsymbol{A}-\boldsymbol{b} \boldsymbol{b}^{\prime}\right)^{-1}=\boldsymbol{A}^{-1}+\left(1-\boldsymbol{b}^{\prime} \boldsymbol{A}^{-1} \boldsymbol{b}\right)^{-1} \boldsymbol{A}^{-1} \boldsymbol{b} \boldsymbol{b}^{\prime} \boldsymbol{A}^{-1} . \tag{A.2}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (exact scalar-denominator hypotheses and omitted derivation): Assume $k \ge 1$, nonsingular $\boldsymbol{A} \in \mathbb{R}^{k \times k}$, and $\boldsymbol{b} \in \mathbb{R}^{k}$ (Horn and Johnson (2012, Section 0.7.4)). The first formula requires $1 + \boldsymbol{b}^{\prime}\boldsymbol{A}^{-1}\boldsymbol{b} \ne 0$ (automatic when $\boldsymbol{A} > 0$, since $\boldsymbol{A}^{-1} > 0$ implies $\boldsymbol{b}^{\prime}\boldsymbol{A}^{-1}\boldsymbol{b} \ge 0$, whereas $k = 1, A = -1, b = 1$ gives $1 + b^{\prime}A^{-1}b = 0$ and singular $A + bb^{\prime} = 0$), and (A.2) requires $1 - \boldsymbol{b}^{\prime}\boldsymbol{A}^{-1}\boldsymbol{b} \ne 0$ (which can fail even when $\boldsymbol{A} > 0$: for $\boldsymbol{A} = \boldsymbol{I}_{k}$ and $\boldsymbol{b} = \boldsymbol{e}_{1}$, $1 - \boldsymbol{b}^{\prime}\boldsymbol{A}^{-1}\boldsymbol{b} = 0$ and $\boldsymbol{I}_{k} - \boldsymbol{e}_{1}\boldsymbol{e}_{1}^{\prime}$ is singular). *Proof*: Apply `Result (A.6 Woodbury matrix identity)` with $m = 1$, $\boldsymbol{B} = \boldsymbol{b} \in \mathbb{R}^{k \times 1}$, $\boldsymbol{D} = \boldsymbol{b}^{\prime} \in \mathbb{R}^{1 \times k}$, and $1 \times 1$ nonsingular $\boldsymbol{C} = [1]$ (resp. $\boldsymbol{C} = [-1]$): for $\boldsymbol{C} = [1]$, $\boldsymbol{C} + \boldsymbol{CDA}^{-1}\boldsymbol{BC} = 1 + \boldsymbol{b}^{\prime}\boldsymbol{A}^{-1}\boldsymbol{b} \ne 0$ is a scalar that commutes past $\boldsymbol{A}^{-1}\boldsymbol{b}$, giving $(\boldsymbol{A} + \boldsymbol{b}\boldsymbol{b}^{\prime})^{-1} = \boldsymbol{A}^{-1} - (1 + \boldsymbol{b}^{\prime}\boldsymbol{A}^{-1}\boldsymbol{b})^{-1}\boldsymbol{A}^{-1}\boldsymbol{b}\boldsymbol{b}^{\prime}\boldsymbol{A}^{-1}$; for $\boldsymbol{C} = [-1]$, $\boldsymbol{C} + \boldsymbol{CDA}^{-1}\boldsymbol{BC} = -(1 - \boldsymbol{b}^{\prime}\boldsymbol{A}^{-1}\boldsymbol{b}) \ne 0$ and $(-1)[-(1 - \boldsymbol{b}^{\prime}\boldsymbol{A}^{-1}\boldsymbol{b})]^{-1}(-1) = -(1 - \boldsymbol{b}^{\prime}\boldsymbol{A}^{-1}\boldsymbol{b})^{-1}$, flipping the outer minus sign to $+$ in (A.2). More generally, for $\boldsymbol{u}, \boldsymbol{v} \in \mathbb{R}^{k}$ with $1 + \boldsymbol{v}^{\prime}\boldsymbol{A}^{-1}\boldsymbol{u} \ne 0$, $(\boldsymbol{A} + \boldsymbol{u}\boldsymbol{v}^{\prime})^{-1} = \boldsymbol{A}^{-1} - (1 + \boldsymbol{v}^{\prime}\boldsymbol{A}^{-1}\boldsymbol{u})^{-1}\boldsymbol{A}^{-1}\boldsymbol{u}\boldsymbol{v}^{\prime}\boldsymbol{A}^{-1}$.

**Note.** Obtained directly by specializing Result (A.6 Woodbury matrix identity) to $C=1$ (or $C=-1$), $\boldsymbol{B}=\boldsymbol{b}$, and $\boldsymbol{D}=\boldsymbol{b}^{\prime}$. Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 297-307; manuscript p. 962.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L309-L320)

---

### Result (A.6 partitioned matrix inverse)

**Depends on:** Definition (A.1 partitioned matrix), Definition (A.6 matrix rank nonsingularity and inverse)

**Regime.** Deterministic; nonsingular 2 x 2 block-partitioned matrix with invertible diagonal blocks A_{11}, A_{22} and invertible Schur complements A_{11.2}, A_{22.1}.

**Delivers.** Block-partitioned matrix inversion formula (A.3).

**Statement.**
The following fact about inverting partitioned matrices is quite useful.

$$
\left[\begin{array}{ll}
\boldsymbol{A}_{11} & \boldsymbol{A}_{12} \\
\boldsymbol{A}_{21} & \boldsymbol{A}_{22}
\end{array}\right]^{-1} \stackrel{\text { def }}{=}\left[\begin{array}{ll}
\boldsymbol{A}^{11} & \boldsymbol{A}^{12} \\
\boldsymbol{A}^{21} & \boldsymbol{A}^{22}
\end{array}\right]=\left[\begin{array}{cc}
\boldsymbol{A}_{11 \cdot 2}^{-1} & -\boldsymbol{A}_{11 \cdot 2}^{-1} \boldsymbol{A}_{12} \boldsymbol{A}_{22}^{-1} \\
-\boldsymbol{A}_{22 \cdot 1}^{-1} \boldsymbol{A}_{21} \boldsymbol{A}_{11}^{-1} & \boldsymbol{A}_{22 \cdot 1}^{-1}
\end{array}\right] \tag{A.3}
$$

where $\boldsymbol{A}_{11 \cdot 2}=\boldsymbol{A}_{11}-\boldsymbol{A}_{12} \boldsymbol{A}_{22}^{-1} \boldsymbol{A}_{21}$ and $\boldsymbol{A}_{22 \cdot 1}=\boldsymbol{A}_{22}-\boldsymbol{A}_{21} \boldsymbol{A}_{11}^{-1} \boldsymbol{A}_{12}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (exact block-invertibility hypotheses and omitted proof of (A.3)): Let $\boldsymbol{A} = \bigl[\begin{smallmatrix}\boldsymbol{A}_{11} & \boldsymbol{A}_{12}\\ \boldsymbol{A}_{21} & \boldsymbol{A}_{22}\end{smallmatrix}\bigr] \in \mathbb{R}^{(k_{1}+k_{2}) \times (k_{1}+k_{2})}$ with square diagonal blocks $\boldsymbol{A}_{11} \in \mathbb{R}^{k_{1} \times k_{1}}$ and $\boldsymbol{A}_{22} \in \mathbb{R}^{k_{2} \times k_{2}}$ ($k_{1}, k_{2} \ge 1$; Horn and Johnson (2012, Section 0.7.3)). Because the printed expression (A.3) invokes $\boldsymbol{A}_{11}^{-1}$, $\boldsymbol{A}_{22}^{-1}$, $\boldsymbol{A}_{11\cdot 2}^{-1}$, and $\boldsymbol{A}_{22\cdot 1}^{-1}$ simultaneously, it requires $\boldsymbol{A}_{11}$, $\boldsymbol{A}_{22}$, and $\boldsymbol{A}$ (hence both Schur complements $\boldsymbol{A}_{22\cdot 1}$ and $\boldsymbol{A}_{11\cdot 2}$) to be nonsingular: nonsingularity of $\boldsymbol{A}$ alone does not imply nonsingularity of $\boldsymbol{A}_{11}$ or $\boldsymbol{A}_{22}$ (counterexample: $\boldsymbol{A} = \bigl[\begin{smallmatrix}0 & 1\\ 1 & 0\end{smallmatrix}\bigr]$ has $\boldsymbol{A}^{-1} = \boldsymbol{A}$ while $A_{11} = A_{22} = 0$ are singular; by contrast, if $\boldsymbol{A} > 0$, then $\boldsymbol{A}_{11} > 0, \boldsymbol{A}_{22} > 0, \boldsymbol{A}_{11\cdot 2} > 0, \boldsymbol{A}_{22\cdot 1} > 0$ all hold automatically). *Proof*: First assume $\boldsymbol{A}_{11}$ and $\boldsymbol{A}_{22\cdot 1} := \boldsymbol{A}_{22} - \boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12}$ are nonsingular. Partitioned multiplication verifies the exact LDU factorization $\boldsymbol{A} = \bigl[\begin{smallmatrix}\boldsymbol{I}_{k_{1}} & \boldsymbol{0}\\ \boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1} & \boldsymbol{I}_{k_{2}}\end{smallmatrix}\bigr]\bigl[\begin{smallmatrix}\boldsymbol{A}_{11} & \boldsymbol{0}\\ \boldsymbol{0} & \boldsymbol{A}_{22\cdot 1}\end{smallmatrix}\bigr]\bigl[\begin{smallmatrix}\boldsymbol{I}_{k_{1}} & \boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12}\\ \boldsymbol{0} & \boldsymbol{I}_{k_{2}}\end{smallmatrix}\bigr]$. Since $\bigl[\begin{smallmatrix}\boldsymbol{I}_{k_{1}} & \boldsymbol{0}\\ \boldsymbol{X} & \boldsymbol{I}_{k_{2}}\end{smallmatrix}\bigr]^{-1} = \bigl[\begin{smallmatrix}\boldsymbol{I}_{k_{1}} & \boldsymbol{0}\\ -\boldsymbol{X} & \boldsymbol{I}_{k_{2}}\end{smallmatrix}\bigr]$ and $\bigl[\begin{smallmatrix}\boldsymbol{I}_{k_{1}} & \boldsymbol{Y}\\ \boldsymbol{0} & \boldsymbol{I}_{k_{2}}\end{smallmatrix}\bigr]^{-1} = \bigl[\begin{smallmatrix}\boldsymbol{I}_{k_{1}} & -\boldsymbol{Y}\\ \boldsymbol{0} & \boldsymbol{I}_{k_{2}}\end{smallmatrix}\bigr]$, inverting in reverse order (`Result (A.6 basic properties of matrix inverses)`) gives $\boldsymbol{A}^{-1} = \bigl[\begin{smallmatrix}\boldsymbol{I}_{k_{1}} & -\boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12}\\ \boldsymbol{0} & \boldsymbol{I}_{k_{2}}\end{smallmatrix}\bigr]\bigl[\begin{smallmatrix}\boldsymbol{A}_{11}^{-1} & \boldsymbol{0}\\ \boldsymbol{0} & \boldsymbol{A}_{22\cdot 1}^{-1}\end{smallmatrix}\bigr]\bigl[\begin{smallmatrix}\boldsymbol{I}_{k_{1}} & \boldsymbol{0}\\ -\boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1} & \boldsymbol{I}_{k_{2}}\end{smallmatrix}\bigr] = \bigl[\begin{smallmatrix}\boldsymbol{A}_{11}^{-1} + \boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12}\boldsymbol{A}_{22\cdot 1}^{-1}\boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1} & -\boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12}\boldsymbol{A}_{22\cdot 1}^{-1}\\ -\boldsymbol{A}_{22\cdot 1}^{-1}\boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1} & \boldsymbol{A}_{22\cdot 1}^{-1}\end{smallmatrix}\bigr]$, establishing $\boldsymbol{A}^{21} = -\boldsymbol{A}_{22\cdot 1}^{-1}\boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1}$ and $\boldsymbol{A}^{22} = \boldsymbol{A}_{22\cdot 1}^{-1}$ without needing $\boldsymbol{A}_{22}^{-1}$. When $\boldsymbol{A}_{22}$ and $\boldsymbol{A}_{11\cdot 2} := \boldsymbol{A}_{11} - \boldsymbol{A}_{12}\boldsymbol{A}_{22}^{-1}\boldsymbol{A}_{21}$ are also nonsingular, the symmetric UDL factorization $\boldsymbol{A} = \bigl[\begin{smallmatrix}\boldsymbol{I}_{k_{1}} & \boldsymbol{A}_{12}\boldsymbol{A}_{22}^{-1}\\ \boldsymbol{0} & \boldsymbol{I}_{k_{2}}\end{smallmatrix}\bigr]\bigl[\begin{smallmatrix}\boldsymbol{A}_{11\cdot 2} & \boldsymbol{0}\\ \boldsymbol{0} & \boldsymbol{A}_{22}\end{smallmatrix}\bigr]\bigl[\begin{smallmatrix}\boldsymbol{I}_{k_{1}} & \boldsymbol{0}\\ \boldsymbol{A}_{22}^{-1}\boldsymbol{A}_{21} & \boldsymbol{I}_{k_{2}}\end{smallmatrix}\bigr]$ similarly yields $\boldsymbol{A}^{11} = \boldsymbol{A}_{11\cdot 2}^{-1}$ and $\boldsymbol{A}^{12} = -\boldsymbol{A}_{11\cdot 2}^{-1}\boldsymbol{A}_{12}\boldsymbol{A}_{22}^{-1}$, completing (A.3) by uniqueness of $\boldsymbol{A}^{-1}$.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 309-324; manuscript p. 962.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L449-L476). Also: [`result_A_6_partitioned_matrix_inverse_posDef`](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L478-L489)

---

### Result (A.6 alternative partitioned inverse expressions)

**Depends on:** Result (A.6 Woodbury matrix identity), Result (A.6 partitioned matrix inverse)

**Regime.** Deterministic; nonsingular 2 x 2 block-partitioned matrix with invertible diagonal blocks and invertible Schur complements.

**Delivers.** Alternative Woodbury-based representations for the inverse blocks A^{11}, A^{22}, A^{12}, and A^{21}.

**Statement.**
There are alternative algebraic representations for the components. For example, using the Woodbury matrix identity you can show the following alternative expressions

$$
\begin{aligned}
& \boldsymbol{A}^{11}=\boldsymbol{A}_{11}^{-1}+\boldsymbol{A}_{11}^{-1} \boldsymbol{A}_{12} \boldsymbol{A}_{22 \cdot 1}^{-1} \boldsymbol{A}_{21} \boldsymbol{A}_{11}^{-1} \\
& \boldsymbol{A}^{22}=\boldsymbol{A}_{22}^{-1}+\boldsymbol{A}_{22}^{-1} \boldsymbol{A}_{21} \boldsymbol{A}_{11 \cdot 2}^{-1} \boldsymbol{A}_{12} \boldsymbol{A}_{22}^{-1} \\
& \boldsymbol{A}^{12}=-\boldsymbol{A}_{11}^{-1} \boldsymbol{A}_{12} \boldsymbol{A}_{22 \cdot 1}^{-1} \\
& \boldsymbol{A}^{21}=-\boldsymbol{A}_{22}^{-1} \boldsymbol{A}_{21} \boldsymbol{A}_{11 \cdot 2}^{-1} .
\end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of alternative partitioned inverse blocks): Note that the first and third formulas ($\boldsymbol{A}^{11} = \boldsymbol{A}_{11}^{-1} + \boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12}\boldsymbol{A}_{22\cdot 1}^{-1}\boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1}$ and $\boldsymbol{A}^{12} = -\boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12}\boldsymbol{A}_{22\cdot 1}^{-1}$) require only $\boldsymbol{A}_{11}$ and $\boldsymbol{A}_{22\cdot 1}$ nonsingular (even if $\boldsymbol{A}_{22}$ is singular, as shown by the LDU factorization in `Result (A.6 partitioned matrix inverse)`), whereas the second and fourth formulas require only $\boldsymbol{A}_{22}$ and $\boldsymbol{A}_{11\cdot 2}$ nonsingular; when all four matrices are nonsingular, equivalence with (A.3) also follows algebraically via `Result (A.6 Woodbury matrix identity)` (Horn and Johnson (2012, Section 0.7.3)). *Proof*: Applying `Result (A.6 Woodbury matrix identity)` to $\boldsymbol{A}_{11\cdot 2}^{-1} = (\boldsymbol{A}_{11} + \boldsymbol{A}_{12}(-\boldsymbol{A}_{22}^{-1})\boldsymbol{A}_{21})^{-1}$ gives inner matrix $-\boldsymbol{A}_{22}^{-1} + (-\boldsymbol{A}_{22}^{-1})\boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12}(-\boldsymbol{A}_{22}^{-1}) = -\boldsymbol{A}_{22}^{-1}(\boldsymbol{A}_{22} - \boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12})\boldsymbol{A}_{22}^{-1} = -\boldsymbol{A}_{22}^{-1}\boldsymbol{A}_{22\cdot 1}\boldsymbol{A}_{22}^{-1}$, so $(-\boldsymbol{A}_{22}^{-1})(-\boldsymbol{A}_{22}^{-1}\boldsymbol{A}_{22\cdot 1}\boldsymbol{A}_{22}^{-1})^{-1}(-\boldsymbol{A}_{22}^{-1}) = -\boldsymbol{A}_{22\cdot 1}^{-1}$, yielding $\boldsymbol{A}^{11} = \boldsymbol{A}_{11\cdot 2}^{-1} = \boldsymbol{A}_{11}^{-1} + \boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12}\boldsymbol{A}_{22\cdot 1}^{-1}\boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1}$; interchanging indices $1 \leftrightarrow 2$ gives $\boldsymbol{A}^{22} = \boldsymbol{A}_{22\cdot 1}^{-1} = \boldsymbol{A}_{22}^{-1} + \boldsymbol{A}_{22}^{-1}\boldsymbol{A}_{21}\boldsymbol{A}_{11\cdot 2}^{-1}\boldsymbol{A}_{12}\boldsymbol{A}_{22}^{-1}$. For the off-diagonal blocks, expanding both sides verifies the push-through identity $\boldsymbol{A}_{11\cdot 2}\boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12} = \boldsymbol{A}_{12} - \boldsymbol{A}_{12}\boldsymbol{A}_{22}^{-1}\boldsymbol{A}_{21}\boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12} = \boldsymbol{A}_{12}\boldsymbol{A}_{22}^{-1}\boldsymbol{A}_{22\cdot 1}$; pre-multiplying by $-\boldsymbol{A}_{11\cdot 2}^{-1}$ and post-multiplying by $\boldsymbol{A}_{22\cdot 1}^{-1}$ gives $-\boldsymbol{A}_{11}^{-1}\boldsymbol{A}_{12}\boldsymbol{A}_{22\cdot 1}^{-1} = -\boldsymbol{A}_{11\cdot 2}^{-1}\boldsymbol{A}_{12}\boldsymbol{A}_{22}^{-1} = \boldsymbol{A}^{12}$, and swapping $1 \leftrightarrow 2$ gives $\boldsymbol{A}^{21} = -\boldsymbol{A}_{22}^{-1}\boldsymbol{A}_{21}\boldsymbol{A}_{11\cdot 2}^{-1}$.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 325-334; manuscript p. 962.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L491-L529). Also: [`result_A_6_alternative_partitioned_inverse_expressions_isUnit`](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L531-L558)

---

### Definition (A.6 Moore-Penrose generalized inverse)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.4 matrix multiplication)

**Statement.**
Even if a matrix $\boldsymbol{A}$ does not possess an inverse we define the **Moore-Penrose generalized inverse** $\boldsymbol{A}^{-}$ as the matrix which satisfies

$$
\begin{gathered}
\boldsymbol{A} \boldsymbol{A}^{-} \boldsymbol{A}=\boldsymbol{A} \\
\boldsymbol{A}^{-} \boldsymbol{A} \boldsymbol{A}^{-}=\boldsymbol{A}^{-} \\
\boldsymbol{A} \boldsymbol{A}^{-} \text { is symmetric } \\
\boldsymbol{A}^{-} \boldsymbol{A} \text { is symmetric. }
\end{gathered}
$$

For any matrix $\boldsymbol{A}$, the Moore-Penrose generalized inverse $\boldsymbol{A}^{-}$ exists and is unique.

**Note (addendum).** Mathematical completion (omitted proof of existence and uniqueness of $\boldsymbol{A}^{-}$): Let $\boldsymbol{A} \in \mathbb{R}^{k \times r}$, so $\boldsymbol{A}^{-} \in \mathbb{R}^{r \times k}$ (over $\mathbb{C}$, replace transpose by conjugate transpose). Distinguish a general $1$-inverse satisfying only $\boldsymbol{AGA} = \boldsymbol{A}$—which is non-unique whenever $\operatorname{rank}(\boldsymbol{A}) < \max(k, r)$ (e.g., $\boldsymbol{A} = \bigl[\begin{smallmatrix}1 & 0\\ 0 & 0\end{smallmatrix}\bigr]$ has $\boldsymbol{G} = \bigl[\begin{smallmatrix}1 & b\\ c & d\end{smallmatrix}\bigr]$ satisfying $\boldsymbol{AGA} = \boldsymbol{A}$ for all $b, c, d \in \mathbb{R}$)—from the unique Moore–Penrose inverse $\boldsymbol{A}^{-}$ (Penrose (1955, Theorem 1); Magnus and Neudecker (2019, Theorem 2.4)). *Uniqueness*: Suppose $\boldsymbol{B}, \boldsymbol{C} \in \mathbb{R}^{r \times k}$ both satisfy (1) $\boldsymbol{AXA} = \boldsymbol{A}$, (2) $\boldsymbol{XAX} = \boldsymbol{X}$, (3) $(\boldsymbol{AX})^{\prime} = \boldsymbol{AX}$, and (4) $(\boldsymbol{XA})^{\prime} = \boldsymbol{XA}$. Using (1) and (3), $\boldsymbol{AB} = (\boldsymbol{AB})^{\prime} = \boldsymbol{B}^{\prime}\boldsymbol{A}^{\prime} = \boldsymbol{B}^{\prime}(\boldsymbol{ACA})^{\prime} = \boldsymbol{B}^{\prime}\boldsymbol{A}^{\prime}\boldsymbol{C}^{\prime}\boldsymbol{A}^{\prime} = (\boldsymbol{AB})^{\prime}(\boldsymbol{AC})^{\prime} = \boldsymbol{ABAC} = \boldsymbol{AC}$; using (1) and (4), $\boldsymbol{BA} = (\boldsymbol{BA})^{\prime} = \boldsymbol{A}^{\prime}\boldsymbol{B}^{\prime} = (\boldsymbol{ACA})^{\prime}\boldsymbol{B}^{\prime} = \boldsymbol{A}^{\prime}\boldsymbol{C}^{\prime}\boldsymbol{A}^{\prime}\boldsymbol{B}^{\prime} = (\boldsymbol{CA})^{\prime}(\boldsymbol{BA})^{\prime} = \boldsymbol{CABA} = \boldsymbol{CA}$; hence (2) gives $\boldsymbol{B} = \boldsymbol{BAB} = \boldsymbol{BAC} = \boldsymbol{CAC} = \boldsymbol{C}$. *Existence*: If $\boldsymbol{A} = \boldsymbol{0}$, $\boldsymbol{A}^{-} = \boldsymbol{0}$ satisfies (1)–(4). If $m := \operatorname{rank}(\boldsymbol{A}) \ge 1$, let $\boldsymbol{F} \in \mathbb{R}^{k \times m}$ have columns forming a basis of $\operatorname{col}(\boldsymbol{A})$, so $\boldsymbol{A} = \boldsymbol{FG}$ for a unique $\boldsymbol{G} \in \mathbb{R}^{m \times r}$, where $\operatorname{rank}(\boldsymbol{F}) = \operatorname{rank}(\boldsymbol{G}) = m$ implies $\boldsymbol{F}^{\prime}\boldsymbol{F} \in \mathbb{R}^{m \times m}$ and $\boldsymbol{GG}^{\prime} \in \mathbb{R}^{m \times m}$ are nonsingular (`Definition (A.6 matrix rank nonsingularity and inverse)`). Setting $\boldsymbol{A}^{-} := \boldsymbol{G}^{\prime}(\boldsymbol{GG}^{\prime})^{-1}(\boldsymbol{F}^{\prime}\boldsymbol{F})^{-1}\boldsymbol{F}^{\prime}$ gives symmetric products $\boldsymbol{AA}^{-} = \boldsymbol{F}(\boldsymbol{F}^{\prime}\boldsymbol{F})^{-1}\boldsymbol{F}^{\prime}$ and $\boldsymbol{A}^{-}\boldsymbol{A} = \boldsymbol{G}^{\prime}(\boldsymbol{GG}^{\prime})^{-1}\boldsymbol{G}$ satisfying $\boldsymbol{AA}^{-}\boldsymbol{A} = \boldsymbol{FG} = \boldsymbol{A}$ and $\boldsymbol{A}^{-}\boldsymbol{AA}^{-} = \boldsymbol{A}^{-}$ (reducing to $\boldsymbol{A}^{-} = (\boldsymbol{A}^{\prime}\boldsymbol{A})^{-1}\boldsymbol{A}^{\prime}$ when $\operatorname{rank}(\boldsymbol{A}) = r$ and $\boldsymbol{A}^{-} = \boldsymbol{A}^{\prime}(\boldsymbol{AA}^{\prime})^{-1}$ when $\operatorname{rank}(\boldsymbol{A}) = k$; Magnus and Neudecker (2019, Theorem 2.5)).

**Note.** The final sentence of the passage states without proof that for any matrix $\boldsymbol{A}$, the Moore-Penrose generalized inverse $\boldsymbol{A}^{-}$ exists and is unique. Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 336-347; manuscript p. 962.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (2) Penrose, Roger (1955): “A generalized inverse for matrices,” *Mathematical Proceedings of the Cambridge Philosophical Society*, 51, 406-413. · [DOI 10.1017/s0305004100030401](https://doi.org/10.1017/s0305004100030401)

---

### Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices)

**Depends on:** Definition (A.4 scalar product vector inner product and orthogonality), Definition (A.4 orthogonal and orthonormal matrices), Definition (A.6 matrix rank nonsingularity and inverse)

**Statement.**
We say that two $k \times 1$ vectors $\boldsymbol{h}_{1}$ and $\boldsymbol{h}_{2}$ are **orthogonal** if $\boldsymbol{h}_{1}^{\prime} \boldsymbol{h}_{2}=0$. This means that they are perpendicular.

We say that a $k \times 1$ vector $\boldsymbol{h}$ is a **unit vector** if $\boldsymbol{h}^{\prime} \boldsymbol{h}=1$. This means that it has unit length in $\mathbb{R}^{k}$.

We say that two $k \times 1$ vectors $\boldsymbol{h}_{1}$ and $\boldsymbol{h}_{2}$ are **orthonormal** if they are orthogonal unit vectors.

We say that the $k \times m_{1}$ and $k \times m_{2}$ matrices $\boldsymbol{H}_{1}$ and $\boldsymbol{H}_{2}$ are **orthogonal** if $\boldsymbol{H}_{1}^{\prime} \boldsymbol{H}_{2}=0$.

We say that the $k \times m$ $(k \geq m)$ matrix $\boldsymbol{H}$ is **orthonormal** if $\boldsymbol{H}^{\prime} \boldsymbol{H}=\boldsymbol{I}_{m}$. This means that the columns of $\boldsymbol{H}$ are orthonormal. Some call $\boldsymbol{H}$ an orthogonal matrix.

Typically an orthonormal matrix is written as $\boldsymbol{H}$.

If $\boldsymbol{H}$ is a $k \times k$ orthogonal matrix then it has full rank $k, \boldsymbol{H}^{\prime} \boldsymbol{H}=\boldsymbol{I}_{k}, \boldsymbol{H} \boldsymbol{H}^{\prime}=\boldsymbol{I}_{k}$, and $\boldsymbol{H}^{-1}=\boldsymbol{H}^{\prime}$.

**Note (addendum).** Mathematical completion: Verification of the closing claim for square $\boldsymbol{H} \in \mathbb{R}^{k \times k}$ satisfying $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{k}$ (`Matrix.mem_orthogonalGroup_iff` in `Mathlib`): if $\boldsymbol{Hc} = \boldsymbol{0}$, then $\boldsymbol{c} = \boldsymbol{I}_{k}\boldsymbol{c} = \boldsymbol{H}^{\prime}\boldsymbol{Hc} = \boldsymbol{0}$, so $\ker(\boldsymbol{H}) = \{\boldsymbol{0}\}$ and $\operatorname{rank}(\boldsymbol{H}) = k$; hence $\boldsymbol{H}^{-1}$ exists (`Definition (A.6 matrix rank nonsingularity and inverse)`), right-multiplying $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{k}$ by $\boldsymbol{H}^{-1}$ gives $\boldsymbol{H}^{-1} = \boldsymbol{H}^{\prime}$, and $\boldsymbol{HH}^{\prime} = \boldsymbol{HH}^{-1} = \boldsymbol{I}_{k}$ (whereas for rectangular $k \times m$ $\boldsymbol{H}$ with $k > m$, $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{m}$ implies $\operatorname{rank}(\boldsymbol{H}) = m$, not $\boldsymbol{HH}^{\prime} = \boldsymbol{I}_{k}$).

**Note.** Section A.7 Orthogonal and Orthonormal Matrices. Source passage: Appendix_A/Appendix_A.md, lines 369-381; manuscript p. 963.

---

### Definition (A.8 determinant)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices)

**Statement.**
The **determinant** is a measure of the volume of a square matrix. It is written as $\operatorname{det} \boldsymbol{A}$ or $|\boldsymbol{A}|$. In this textbook we use $\operatorname{det} \boldsymbol{A}$ for clarity.

While the determinant is widely used, its precise definition is rarely needed. However, we present the definition here for completeness. Let $\boldsymbol{A}=\left(a_{i j}\right)$ be a $k \times k$ matrix. Let $\pi=\left(j_{1}, \ldots, j_{k}\right)$ denote a permutation of $(1, \ldots, k)$. There are $k!$ such permutations. There is a unique count of the number of inversions of the indices of such permutations (relative to the natural order ( $1, \ldots, k$ ), and let $\varepsilon_{\pi}=+1$ if this count is even and $\varepsilon_{\pi}=-1$ if the count is odd. Then the determinant of $\boldsymbol{A}$ is defined as

$$
\operatorname{det} \boldsymbol{A}=\sum_{\pi} \varepsilon_{\pi} a_{1 j_{1}} a_{2 j_{2}} \cdots a_{k j_{k}} .
$$

**Note (addendum).** Mathematical completion: Formally, for $\pi = (j_{1}, \dots, j_{k})$ in the symmetric group $S_{k}$ of bijections on $\{1, \dots, k\}$ (`Equiv.Perm (Fin k)` in `Mathlib`, `Matrix.det_apply`), the inversion count is $\operatorname{inv}(\pi) := |\{(u, v) : 1 \le u < v \le k,\; \pi(u) > \pi(v)\}|$, and the permutation sign $\varepsilon_{\pi} := (-1)^{\operatorname{inv}(\pi)} \in \{+1, -1\} = \prod_{1 \le u < v \le k} \frac{\pi(v) - \pi(u)}{v - u}$ is a group homomorphism $\varepsilon_{\pi \circ \sigma} = \varepsilon_{\pi}\varepsilon_{\sigma}$ satisfying $\varepsilon_{\pi^{-1}} = \varepsilon_{\pi}$ and $\varepsilon_{\pi \circ (u\,v)} = -\varepsilon_{\pi}$ for every transposition $(u\,v)$ ($u \ne v$). Geometrically, $\operatorname{det}\boldsymbol{A} \in \mathbb{R}$ is the *signed* volume scaling factor of $\boldsymbol{A}$ on $\mathbb{R}^{k}$, while the unsigned $k$-dimensional Lebesgue volume of $\boldsymbol{A}([0, 1]^{k})$ is $|\operatorname{det}\boldsymbol{A}|$.

**Note.** Section A.8 Determinant. Source passage: Appendix_A/Appendix_A.md, lines 385-391; manuscript p. 963.

---

### Definition (A.8 minor cofactor and Laplace expansion)

**Depends on:** Definition (A.8 determinant)

**Statement.**
For a square matrix $\boldsymbol{A}$ the **minor** $M_{i j}$ of the $i j^{th}$ element $a_{i j}$ is the determinant of the matrix obtained by removing the $i^{th}$ row and $j^{th}$ column of $\boldsymbol{A}$. The **cofactor** of the $i j^{th}$ element is $C_{i j}=(-1)^{i+j} M_{i j}$. An important representation known as **Laplace's expansion** relates the determinant of $\boldsymbol{A}$ to its cofactors:

$$
\operatorname{det} \boldsymbol{A}=\sum_{j=1}^{k} a_{i j} C_{i j} .
$$

This holds for all $i=1,,.., k$. This is often presented as a method for computation of a determinant.

**Note (addendum).** Mathematical completion (omitted proof of Laplace's cofactor expansion and alien-cofactor orthogonality): Assume $k \ge 2$ (for $k = 1$, set $M_{11} := 1$ and $C_{11} := 1$ so $\operatorname{det}[a_{11}] = a_{11}C_{11}$; Horn and Johnson (2012, Section 0.3.1) and Magnus and Neudecker (2019, Section 1.9)). *Proof*: Fix row $i \in \{1, \dots, k\}$ and partition $S_{k} = \bigsqcup_{j=1}^{k} \{\pi \in S_{k} : \pi(i) = j\}$. Every $\pi \in S_{k}$ with $\pi(i) = j$ corresponds bijectively to a permutation $\sigma \in S_{k-1}$ mapping the ordered $(k - 1)$-tuple $(1, \dots, \hat{\imath}, \dots, k)$ to $(1, \dots, \hat{\jmath}, \dots, k)$; shifting row $i$ past rows $1, \dots, i - 1$ and value $j$ past $1, \dots, j - 1$ changes the inversion parity by $(i - 1) + (j - 1) \equiv i + j \pmod{2}$, so $\varepsilon_{\pi} = (-1)^{i+j}\varepsilon_{\sigma}$ and $\sum_{\pi : \pi(i)=j} \varepsilon_{\pi}\prod_{m=1}^{k} a_{m,\pi(m)} = a_{ij}(-1)^{i+j}M_{ij} = a_{ij}C_{ij}$, whose sum over $j = 1, \dots, k$ yields $\operatorname{det}\boldsymbol{A} = \sum_{j=1}^{k} a_{ij}C_{ij}$ (and symmetrically along column $j$, $\operatorname{det}\boldsymbol{A} = \sum_{i=1}^{k} a_{ij}C_{ij}$). Moreover, for $\ell \ne i$, $\sum_{j=1}^{k} a_{ij}C_{\ell j}$ is the row-$\ell$ cofactor expansion of the matrix $\tilde{\boldsymbol{A}}$ formed by replacing row $\ell$ of $\boldsymbol{A}$ with row $i$; because rows $i$ and $\ell$ of $\tilde{\boldsymbol{A}}$ coincide, pairing $\pi \in S_{k}$ with $\pi^{\prime} := \pi \circ (i\,\ell)$ cancels $\varepsilon_{\pi^{\prime}} = -\varepsilon_{\pi}$ in `Definition (A.8 determinant)`, giving $\sum_{j=1}^{k} a_{ij}C_{\ell j} = (\operatorname{det}\boldsymbol{A})\mathbb{1}\{i = \ell\}$.

**Note.** Defines minors $M_{ij}$ and cofactors $C_{ij}=(-1)^{i+j}M_{ij}$ and states Laplace's cofactor expansion $\operatorname{det}\boldsymbol{A}=\sum_{j=1}^{k}a_{ij}C_{ij}$ along any row $i$. Section A.8 Determinant. Source passage: Appendix_A/Appendix_A.md, lines 402-408; manuscript p. 963.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Theorem A.1

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.1 identity matrix), Definition (A.1 partitioned matrix), Definition (A.4 matrix multiplication), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Definition (A.8 determinant), Definition (A.8 minor cofactor and Laplace expansion)

**Regime.** Deterministic; square matrices (k x k unless dimensions are stated explicitly, nonsingular where inverted).

**Delivers.** Twelve algebraic identities and characterizations for determinants, block determinants, nonsingularity, and cofactor matrix inversion.

**Statement.**
**Theorem A.1** Properties of the determinant

1. $\operatorname{det}(\boldsymbol{A})=\operatorname{det}\left(\boldsymbol{A}^{\prime}\right)$
2. $\operatorname{det}(c \boldsymbol{A})=c^{k} \operatorname{det} \boldsymbol{A}$
3. $\operatorname{det}(\boldsymbol{A B})=\operatorname{det}(\boldsymbol{B} \boldsymbol{A})=(\operatorname{det} \boldsymbol{A})(\operatorname{det} \boldsymbol{B})$
4. $\operatorname{det}\left(\boldsymbol{A}^{-1}\right)=(\operatorname{det} \boldsymbol{A})^{-1}$
5. $\operatorname{det}\left[\begin{array}{ll}\boldsymbol{A} & \boldsymbol{B} \\ \boldsymbol{C} & \boldsymbol{D}\end{array}\right]=(\operatorname{det} \boldsymbol{D}) \operatorname{det}\left(\boldsymbol{A}-\boldsymbol{B} \boldsymbol{D}^{-1} \boldsymbol{C}\right)$ if $\operatorname{det} \boldsymbol{D} \neq 0$
6. $\operatorname{det}\left[\begin{array}{ll}\boldsymbol{A} & \boldsymbol{B} \\ \mathbf{0} & \boldsymbol{D}\end{array}\right]=\operatorname{det}(\boldsymbol{A})(\operatorname{det} \boldsymbol{D})$ and $\operatorname{det}\left[\begin{array}{ll}\boldsymbol{A} & \mathbf{0} \\ \boldsymbol{C} & \boldsymbol{D}\end{array}\right]=\operatorname{det}(\boldsymbol{A})(\operatorname{det} \boldsymbol{D})$
7. If $\boldsymbol{A}$ is $p \times q$ and $\boldsymbol{B}$ is $q \times p$ then $\operatorname{det}\left(\boldsymbol{I}_{p}+\boldsymbol{A} \boldsymbol{B}\right)=\operatorname{det}\left(\boldsymbol{I}_{q}+\boldsymbol{B} \boldsymbol{A}\right)$
8. If $\boldsymbol{A}$ and $\boldsymbol{D}$ are invertible then $\operatorname{det}\left(\boldsymbol{A}-\boldsymbol{B} \boldsymbol{D}^{-1} \boldsymbol{C}\right)=\frac{\operatorname{det}(\boldsymbol{A})}{\operatorname{det}(\boldsymbol{D})} \operatorname{det}\left(\boldsymbol{D}-\boldsymbol{C A}^{-1} \boldsymbol{B}\right)$
9. $\operatorname{det} \boldsymbol{A} \neq 0$ if and only if $\boldsymbol{A}$ is nonsingular
10. If $\boldsymbol{A}$ is triangular (upper or lower), then $\operatorname{det} \boldsymbol{A}=\prod_{i=1}^{k} a_{i i}$
11. If $\boldsymbol{A}$ is orthonormal, then $\operatorname{det} \boldsymbol{A}= \pm 1$
12. $\boldsymbol{A}^{-1}=(\operatorname{det} \boldsymbol{A})^{-1} \boldsymbol{C}$ where $\boldsymbol{C}=\left(C_{i j}\right)$ is the matrix of cofactors

**Proof.** Not proved in source.

**Note (addendum).** Part 12 prints $\boldsymbol{A}^{-1}=(\operatorname{det}\boldsymbol{A})^{-1}\boldsymbol{C}$ where $\boldsymbol{C}=(C_{ij})$ is the matrix of cofactors, omitting the transpose on $\boldsymbol{C}$. Because $\sum_{j=1}^{k} a_{ij} C_{kj} = (\operatorname{det}\boldsymbol{A})\,\mathbb{1}\{i=k\}$, the inverse equals $(\operatorname{det}\boldsymbol{A})^{-1}\boldsymbol{C}^{\prime}$ rather than $(\operatorname{det}\boldsymbol{A})^{-1}\boldsymbol{C}$ whenever $\boldsymbol{A}$ is non-symmetric.

**Note (addendum).** Mathematical completion (exact conformability hypotheses and omitted proofs of all 12 determinant properties): Unless otherwise stated, $\boldsymbol{A}, \boldsymbol{B} \in \mathbb{R}^{k \times k}$ ($k \ge 1$); in item 3 both $\boldsymbol{A}$ and $\boldsymbol{B}$ must be square $k \times k$ (for $\boldsymbol{A} = (1, 0)$ and $\boldsymbol{B} = (1, 0)^{\prime}$, $\operatorname{det}(\boldsymbol{AB}) = 1 \ne 0 = \operatorname{det}(\boldsymbol{BA})$ and $\operatorname{det}\boldsymbol{A}$ is undefined); in items 4 and 12 $\boldsymbol{A}$ must be nonsingular; in items 5, 6, and 8 the diagonal blocks $\boldsymbol{A} \in \mathbb{R}^{p \times p}$ and $\boldsymbol{D} \in \mathbb{R}^{q \times q}$ must be square (Horn and Johnson (2012, Section 0.3) and Horn and Johnson (2012, Section 0.8.5)). *Proofs*: (1) Reindexing $\prod_{m=1}^{k} a_{\pi(m),m} = \prod_{r=1}^{k} a_{r,\pi^{-1}(r)}$ via $r = \pi(m)$ and using the bijection $\pi \mapsto \pi^{-1}$ on $S_{k}$ with $\varepsilon_{\pi^{-1}} = \varepsilon_{\pi}$ gives $\operatorname{det}(\boldsymbol{A}^{\prime}) = \operatorname{det}(\boldsymbol{A})$. (2) Factoring $c$ from each of the $k$ entries in $\prod_{m=1}^{k} (ca_{m,\pi(m)}) = c^{k}\prod_{m=1}^{k} a_{m,\pi(m)}$ gives $\operatorname{det}(c\boldsymbol{A}) = c^{k}\operatorname{det}\boldsymbol{A}$. (10) If $\boldsymbol{A}$ is upper (resp. lower) triangular, $\prod_{m=1}^{k} a_{m,\pi(m)} = 0$ whenever $\pi(m) < m$ (resp. $\pi(m) > m$) for some $m$; since $\sum_{m=1}^{k}(\pi(m) - m) = 0$, $\pi(m) \ge m$ (resp. $\le m$) for all $m$ forces $\pi = \mathrm{id}$, leaving $\varepsilon_{\mathrm{id}}\prod_{i=1}^{k} a_{ii} = \prod_{i=1}^{k} a_{ii}$ (in particular $\operatorname{det}\boldsymbol{I}_{k} = 1$). (3) Expanding $(\boldsymbol{AB})_{mr} = \sum_{\ell_{m}=1}^{k} a_{m,\ell_{m}}b_{\ell_{m},r}$ in `Definition (A.8 determinant)` gives $\operatorname{det}(\boldsymbol{AB}) = \sum_{\ell_{1},\dots,\ell_{k}=1}^{k} a_{1,\ell_{1}}\cdots a_{k,\ell_{k}}(\sum_{\pi \in S_{k}} \varepsilon_{\pi} b_{\ell_{1},\pi(1)}\cdots b_{\ell_{k},\pi(k)})$; the inner sum vanishes whenever $(\ell_{1}, \dots, \ell_{k})$ repeats an index (transposition pairing) and equals $\varepsilon_{\sigma}\operatorname{det}\boldsymbol{B}$ when $\sigma = (\ell_{1}, \dots, \ell_{k}) \in S_{k}$ (substituting $\pi = \tau \circ \sigma$, $\varepsilon_{\pi} = \varepsilon_{\tau}\varepsilon_{\sigma}$), yielding $\operatorname{det}(\boldsymbol{AB}) = (\operatorname{det}\boldsymbol{A})(\operatorname{det}\boldsymbol{B}) = \operatorname{det}(\boldsymbol{BA})$. (4) Applying (3) and (10) to $\boldsymbol{AA}^{-1} = \boldsymbol{I}_{k}$ gives $(\operatorname{det}\boldsymbol{A})(\operatorname{det}\boldsymbol{A}^{-1}) = 1$, so $\operatorname{det}\boldsymbol{A} \ne 0$ and $\operatorname{det}(\boldsymbol{A}^{-1}) = (\operatorname{det}\boldsymbol{A})^{-1}$. (9 & 12) From `Definition (A.8 minor cofactor and Laplace expansion)`, $\sum_{j=1}^{k} a_{ij}C_{\ell j} = (\operatorname{det}\boldsymbol{A})\mathbb{1}\{i = \ell\}$ means $\boldsymbol{AC}^{\prime} = (\operatorname{det}\boldsymbol{A})\boldsymbol{I}_{k}$ (and $\boldsymbol{C}^{\prime}\boldsymbol{A} = (\operatorname{det}\boldsymbol{A})\boldsymbol{I}_{k}$ via $\boldsymbol{A}^{\prime}$), where $\boldsymbol{C}^{\prime} = \operatorname{adj}(\boldsymbol{A})$ is the *transposed* cofactor matrix (see addendum on item 12); thus $\operatorname{det}\boldsymbol{A} \ne 0$ implies $\boldsymbol{A}$ is nonsingular with corrected inverse $\boldsymbol{A}^{-1} = (\operatorname{det}\boldsymbol{A})^{-1}\boldsymbol{C}^{\prime}$, while nonsingularity of $\boldsymbol{A}$ implies $\operatorname{det}\boldsymbol{A} \ne 0$ by (4), proving (9). (6) For $\boldsymbol{M} = \bigl[\begin{smallmatrix}\boldsymbol{A} & \boldsymbol{B}\\ \boldsymbol{0} & \boldsymbol{D}\end{smallmatrix}\bigr]$, any $\pi \in S_{p+q}$ with non-zero product must map $\{p+1, \dots, p+q\}$ into itself, decomposing $\pi = (\sigma, \tau) \in S_{p} \times S_{q}$ with $\varepsilon_{\pi} = \varepsilon_{\sigma}\varepsilon_{\tau}$ and factoring $\operatorname{det}\boldsymbol{M} = (\operatorname{det}\boldsymbol{A})(\operatorname{det}\boldsymbol{D})$ (and (1) gives the lower-block-triangular case). (5 & 8) When $\operatorname{det}\boldsymbol{D} \ne 0$, $\boldsymbol{D}^{-1}$ exists by (9), and applying (3), (6), and (10) to $\bigl[\begin{smallmatrix}\boldsymbol{A} & \boldsymbol{B}\\ \boldsymbol{C} & \boldsymbol{D}\end{smallmatrix}\bigr] = \bigl[\begin{smallmatrix}\boldsymbol{I}_{p} & \boldsymbol{BD}^{-1}\\ \boldsymbol{0} & \boldsymbol{I}_{q}\end{smallmatrix}\bigr]\bigl[\begin{smallmatrix}\boldsymbol{A} - \boldsymbol{BD}^{-1}\boldsymbol{C} & \boldsymbol{0}\\ \boldsymbol{0} & \boldsymbol{D}\end{smallmatrix}\bigr]\bigl[\begin{smallmatrix}\boldsymbol{I}_{p} & \boldsymbol{0}\\ \boldsymbol{D}^{-1}\boldsymbol{C} & \boldsymbol{I}_{q}\end{smallmatrix}\bigr]$ yields (5); equating (5) with the symmetric LDU reduction $(\operatorname{det}\boldsymbol{A})\operatorname{det}(\boldsymbol{D} - \boldsymbol{CA}^{-1}\boldsymbol{B})$ when $\boldsymbol{A}$ is also invertible gives (8). (7) Applying (5) and its $(1, 1)$-block counterpart to $\bigl[\begin{smallmatrix}\boldsymbol{I}_{p} & -\boldsymbol{A}\\ \boldsymbol{B} & \boldsymbol{I}_{q}\end{smallmatrix}\bigr]$ equates $\operatorname{det}(\boldsymbol{I}_{p} + \boldsymbol{AB}) = \operatorname{det}(\boldsymbol{I}_{q} + \boldsymbol{BA})$ (Sylvester's determinant identity). (11) For $k \times k$ orthonormal $\boldsymbol{A}$ ($\boldsymbol{A}^{\prime}\boldsymbol{A} = \boldsymbol{I}_{k}$), (1), (3), and (10) give $(\operatorname{det}\boldsymbol{A})^{2} = \operatorname{det}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = 1$, so $\operatorname{det}\boldsymbol{A} = \pm 1$.

**Note.** Section A.8 Determinant. Source passage: Appendix_A/Appendix_A.md, lines 410-423; manuscript p. 963-964.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L616-L708)

---

### Definition (A.9 characteristic equation eigenvalues and eigenvectors)

**Depends on:** Definition (A.1 identity matrix), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.8 determinant)

**Statement.**
The **characteristic equation** of a $k \times k$ square matrix $\boldsymbol{A}$ is

$$
\operatorname{det}\left(\lambda \boldsymbol{I}_{k}-\boldsymbol{A}\right)=0 .
$$

The left side is a polynomial of degree $k$ in $\lambda$ so has exactly $k$ roots, which are not necessarily distinct and may be real or complex. They are called the **latent roots**, **characteristic roots**, or **eigenvalues** of $\boldsymbol{A}$. If $\lambda$ is an eigenvalue of $\boldsymbol{A}$ then $\lambda \boldsymbol{I}_{k}-\boldsymbol{A}$ is singular so there exists a non-zero vector $\boldsymbol{h}$ such that $\left(\lambda \boldsymbol{I}_{k}-\boldsymbol{A}\right) \boldsymbol{h}=0$ or

$$
\boldsymbol{A} \boldsymbol{h}=\boldsymbol{h} \lambda .
$$

The vector $\boldsymbol{h}$ is called a **latent vector**, **characteristic vector**, or **eigenvector** of $\boldsymbol{A}$ corresponding to $\lambda$. They are typically normalized so that $\boldsymbol{h}^{\prime} \boldsymbol{h}=1$ and thus $\lambda=\boldsymbol{h}^{\prime} \boldsymbol{A} \boldsymbol{h}$.

Set $\boldsymbol{H}=\left[\boldsymbol{h}_{1} \cdots \boldsymbol{h}_{k}\right]$ and $\Lambda=\operatorname{diag}\left\{\lambda_{1}, \ldots, \lambda_{k}\right\}$. A matrix expression is

$$
\boldsymbol{A H}=\boldsymbol{H} \Lambda
$$

**Note (addendum).** Mathematical completion: Three Lean-4 clarifications (`Matrix.charpoly` in `Mathlib`; Horn and Johnson (2012, Section 1.2)): (1) *Exact degree $k$*: In `Definition (A.8 determinant)` applied to $\lambda\boldsymbol{I}_{k} - \boldsymbol{A}$, the identity permutation $\pi = \mathrm{id}$ contributes $\prod_{i=1}^{k}(\lambda - a_{ii}) = \lambda^{k} - (\sum_{i=1}^{k} a_{ii})\lambda^{k-1} + \cdots$, whereas every $\pi \ne \mathrm{id}$ moves at least two indices and thus contains at most $k - 2$ diagonal factors, so $p_{\boldsymbol{A}}(\lambda) := \operatorname{det}(\lambda\boldsymbol{I}_{k} - \boldsymbol{A})$ is a monic polynomial of exact degree $k$. (2) *Complex roots and normalization*: Over $\mathbb{C}$, the Fundamental Theorem of Algebra guarantees $p_{\boldsymbol{A}}(\lambda) = \prod_{i=1}^{k}(\lambda - \lambda_{i})$ has $k$ roots counted with algebraic multiplicity, and by item 9 of `Theorem A.1` each root $\lambda$ makes $\lambda\boldsymbol{I}_{k} - \boldsymbol{A}$ singular over $\mathbb{C}$ so $\ker(\lambda\boldsymbol{I}_{k} - \boldsymbol{A}) \ne \{\boldsymbol{0}\}$; when $\lambda \in \mathbb{C} \setminus \mathbb{R}$ (e.g., $\boldsymbol{A} = \bigl[\begin{smallmatrix}0 & -1\\ 1 & 0\end{smallmatrix}\bigr]$ has $\lambda = \pm\mathrm{i}$ and $\boldsymbol{h} = (1, \mp\mathrm{i})^{\prime}$), eigenvector normalization must use $\boldsymbol{h}^{*}\boldsymbol{h} = 1$ ($\lambda = \boldsymbol{h}^{*}\boldsymbol{Ah}$) rather than $\boldsymbol{h}^{\prime}\boldsymbol{h} = 1$ (since $(1, -\mathrm{i})^{\prime}(1, -\mathrm{i}) = 0$). (3) *Matrix relation $\boldsymbol{AH} = \boldsymbol{H\Lambda}$*: Choosing $\boldsymbol{H} = [\boldsymbol{h}_{1} \cdots \boldsymbol{h}_{k}]$ with *linearly independent* columns requires $\boldsymbol{A}$ to be non-defective (diagonalizable); for defective matrices such as $\boldsymbol{A} = \bigl[\begin{smallmatrix}0 & 1\\ 0 & 0\end{smallmatrix}\bigr]$ ($\lambda_{1} = \lambda_{2} = 0$, $\dim\ker(\boldsymbol{A}) = 1$), $\boldsymbol{AH} = \boldsymbol{H\Lambda}$ holds only with repeated columns in singular $\boldsymbol{H}$.

**Note.** Section A.9 Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 427-445; manuscript p. 964.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Theorem A.2

**Depends on:** Definition (A.5 trace), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.8 determinant), Definition (A.9 characteristic equation eigenvalues and eigenvectors)

**Regime.** Deterministic; k x k square matrix A (and conformable or nonsingular matrix B where stated).

**Delivers.** Determinant, trace, nonsingularity, product, similarity, and shift properties of eigenvalues and eigenvectors.

**Statement.**
**Theorem A.2** Properties of eigenvalues. Let $\lambda_{i}$ and $\boldsymbol{h}_{i}, i=1, \ldots, k$, denote the $k$ eigenvalues and eigenvectors of a square matrix $\boldsymbol{A}$.

1. $\operatorname{det}(\boldsymbol{A})=\prod_{i=1}^{k} \lambda_{i}$
2. $\operatorname{tr}(\boldsymbol{A})=\sum_{i=1}^{k} \lambda_{i}$
3. $\boldsymbol{A}$ is non-singular if and only if all its eigenvalues are non-zero.
4. The non-zero eigenvalues of $\boldsymbol{A} \boldsymbol{B}$ and $\boldsymbol{B} \boldsymbol{A}$ are identical.
5. If $\boldsymbol{B}$ is non-singular then $\boldsymbol{A}$ and $\boldsymbol{B}^{-1} \boldsymbol{A} \boldsymbol{B}$ have the same eigenvalues.
6. If $\boldsymbol{A} \boldsymbol{h}=\boldsymbol{h} \lambda$ then $(\boldsymbol{I}-\boldsymbol{A}) \boldsymbol{h}=\boldsymbol{h}(1-\lambda)$. So $\boldsymbol{I}-\boldsymbol{A}$ has the eigenvalue $1-\lambda$ and associated eigenvector $\boldsymbol{h}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (multiplicity conventions and omitted proofs of all 6 eigenvalue properties): Let $\boldsymbol{A} \in \mathbb{C}^{k \times k}$ ($k \ge 1$) have characteristic polynomial $p_{\boldsymbol{A}}(\lambda) = \operatorname{det}(\lambda\boldsymbol{I}_{k} - \boldsymbol{A}) = \prod_{i=1}^{k}(\lambda - \lambda_{i})$, where $\lambda_{1}, \dots, \lambda_{k} \in \mathbb{C}$ are counted with *algebraic* multiplicity (Horn and Johnson (2012, Section 1.2), Horn and Johnson (2012, Theorem 1.3.22), and Magnus and Neudecker (2019, Theorem 1.17)). *Proofs*: (1) Evaluating $p_{\boldsymbol{A}}(\lambda)$ at $\lambda = 0$ and applying item 2 of `Theorem A.1` ($c = -1$) gives $(-1)^{k}\operatorname{det}(\boldsymbol{A}) = \operatorname{det}(-\boldsymbol{A}) = \prod_{i=1}^{k}(-\lambda_{i}) = (-1)^{k}\prod_{i=1}^{k} \lambda_{i}$, so $\operatorname{det}(\boldsymbol{A}) = \prod_{i=1}^{k} \lambda_{i}$. (2) Comparing the $\lambda^{k-1}$ coefficient of $p_{\boldsymbol{A}}(\lambda) = \lambda^{k} - (\sum_{i=1}^{k} a_{ii})\lambda^{k-1} + O(\lambda^{k-2})$ (`Definition (A.9 characteristic equation eigenvalues and eigenvectors)`) with Vieta's expansion $\prod_{i=1}^{k}(\lambda - \lambda_{i}) = \lambda^{k} - (\sum_{i=1}^{k} \lambda_{i})\lambda^{k-1} + O(\lambda^{k-2})$ gives $\operatorname{tr}(\boldsymbol{A}) = \sum_{i=1}^{k} \lambda_{i}$. (3) By item 9 of `Theorem A.1` and part 1, $\boldsymbol{A}$ is nonsingular $\iff \operatorname{det}(\boldsymbol{A}) \ne 0 \iff \prod_{i=1}^{k} \lambda_{i} \ne 0 \iff \lambda_{i} \ne 0$ for every $i = 1, \dots, k$. (4) Let $\boldsymbol{A} \in \mathbb{C}^{p \times q}$ and $\boldsymbol{B} \in \mathbb{C}^{q \times p}$ be conformable ($p \ge q$ without loss of generality): for every $\lambda \ne 0$, items 2 and 7 of `Theorem A.1` applied to $-\lambda^{-1}\boldsymbol{A}$ and $\boldsymbol{B}$ give $p_{\boldsymbol{AB}}(\lambda) = \lambda^{p}\operatorname{det}(\boldsymbol{I}_{p} - \lambda^{-1}\boldsymbol{AB}) = \lambda^{p}\operatorname{det}(\boldsymbol{I}_{q} - \lambda^{-1}\boldsymbol{BA}) = \lambda^{p-q}p_{\boldsymbol{BA}}(\lambda)$; since two polynomials agreeing on $\mathbb{C} \setminus \{0\}$ are identical, $\boldsymbol{AB}$ and $\boldsymbol{BA}$ have the exact same non-zero eigenvalues with the exact same algebraic multiplicities (and when $p > q$, $\boldsymbol{AB}$ has $p - q$ additional zero eigenvalues; e.g., $\boldsymbol{A} = (1, 0)^{\prime}, \boldsymbol{B} = (1, 0)$ gives $\boldsymbol{AB} = \operatorname{diag}(1, 0)$ vs $\boldsymbol{BA} = [1]$). (5) For nonsingular $\boldsymbol{B} \in \mathbb{C}^{k \times k}$, items 3 and 4 of `Theorem A.1` give $\operatorname{det}(\lambda\boldsymbol{I}_{k} - \boldsymbol{B}^{-1}\boldsymbol{AB}) = \operatorname{det}(\boldsymbol{B}^{-1}(\lambda\boldsymbol{I}_{k} - \boldsymbol{A})\boldsymbol{B}) = \operatorname{det}(\lambda\boldsymbol{I}_{k} - \boldsymbol{A})$, so $\boldsymbol{A}$ and $\boldsymbol{B}^{-1}\boldsymbol{AB}$ have the same eigenvalues and multiplicities. (6) If $\boldsymbol{Ah} = \lambda\boldsymbol{h}$ ($\boldsymbol{h} \ne \boldsymbol{0}$), then $(\boldsymbol{I}_{k} - \boldsymbol{A})\boldsymbol{h} = (1 - \lambda)\boldsymbol{h}$, and $\operatorname{det}(\mu\boldsymbol{I}_{k} - (\boldsymbol{I}_{k} - \boldsymbol{A})) = (-1)^{k}\operatorname{det}((1 - \mu)\boldsymbol{I}_{k} - \boldsymbol{A})$ preserves algebraic multiplicities.

**Note.** Section A.9 Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 449-456; manuscript p. 964.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L730-L831)

---

### Theorem A.3

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Definition (A.9 characteristic equation eigenvalues and eigenvectors)

**Regime.** Deterministic; k x k real symmetric matrix A.

**Delivers.** Spectral decomposition A = H Lambda H' with real eigenvalues in diagonal Lambda and orthonormal eigenvector matrix H.

**Statement.**
**Theorem A.3 Spectral Decomposition**. If $\boldsymbol{A}$ is a $k \times k$ real symmetric matrix then $\boldsymbol{A}=\boldsymbol{H} \Lambda \boldsymbol{H}^{\prime}$ where $\boldsymbol{H}$ contains the eigenvectors and $\Lambda$ is a diagonal matrix with the eigenvalues on the diagaonal. The eigenvalues are all real and the eigenvector matrix satisfies $\boldsymbol{H}^{\prime} \boldsymbol{H}=\boldsymbol{I}_{k}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of the real spectral theorem): Assume $k \ge 1$ and $\boldsymbol{A} = \boldsymbol{A}^{\prime} \in \mathbb{R}^{k \times k}$ (`Matrix.IsHermitian.spectral_theorem` in `Mathlib`; Horn and Johnson (2012, Theorem 4.1.5) and Magnus and Neudecker (2019, Theorem 1.13)). Symmetry is both necessary and sufficient: any $\boldsymbol{A} = \boldsymbol{H\Lambda H}^{\prime}$ with real $\boldsymbol{H}, \boldsymbol{\Lambda}$ satisfies $\boldsymbol{A}^{\prime} = \boldsymbol{A}$, whereas asymmetric $\boldsymbol{A} = \bigl[\begin{smallmatrix}0 & -1\\ 1 & 0\end{smallmatrix}\bigr]$ has non-real eigenvalues $\pm\mathrm{i}$ and $\bigl[\begin{smallmatrix}0 & 1\\ 0 & 0\end{smallmatrix}\bigr]$ is not diagonalizable. (Note also in the preceding text that eigenvectors for *distinct* eigenvalues are automatically orthogonal since $(\lambda_{i} - \lambda_{j})\boldsymbol{h}_{i}^{\prime}\boldsymbol{h}_{j} = (\boldsymbol{Ah}_{i})^{\prime}\boldsymbol{h}_{j} - \boldsymbol{h}_{i}^{\prime}(\boldsymbol{Ah}_{j}) = 0$, whereas within a repeated eigenspace an orthonormal basis is *chosen*.) *Proof* (by induction on $k$): First, let $\lambda_{1} \in \mathbb{C}$ be any root of $\operatorname{det}(\lambda\boldsymbol{I}_{k} - \boldsymbol{A}) = 0$ with eigenvector $\boldsymbol{z} \in \mathbb{C}^{k} \setminus \{\boldsymbol{0}\}$ ($\boldsymbol{Az} = \lambda_{1}\boldsymbol{z}$). Since $\boldsymbol{A}$ is real symmetric ($\boldsymbol{A}^{*} = \boldsymbol{A}^{\prime} = \boldsymbol{A}$), $\lambda_{1}(\boldsymbol{z}^{*}\boldsymbol{z}) = \boldsymbol{z}^{*}(\boldsymbol{Az}) = (\boldsymbol{A}^{*}\boldsymbol{z})^{*}\boldsymbol{z} = (\boldsymbol{Az})^{*}\boldsymbol{z} = \lambda_{1}^{*}(\boldsymbol{z}^{*}\boldsymbol{z})$; dividing by $\boldsymbol{z}^{*}\boldsymbol{z} = \sum_{j=1}^{k} |z_{j}|^{2} > 0$ gives $\lambda_{1} \in \mathbb{R}$. Writing $\boldsymbol{z} = \boldsymbol{u} + \mathrm{i}\boldsymbol{v}$ ($\boldsymbol{u}, \boldsymbol{v} \in \mathbb{R}^{k}$ not both $\boldsymbol{0}$), $(\boldsymbol{A} - \lambda_{1}\boldsymbol{I}_{k})\boldsymbol{u} = (\boldsymbol{A} - \lambda_{1}\boldsymbol{I}_{k})\boldsymbol{v} = \boldsymbol{0}$ yields a real non-zero eigenvector, normalized to $\boldsymbol{h}_{1} \in \mathbb{R}^{k}$ with $\boldsymbol{h}_{1}^{\prime}\boldsymbol{h}_{1} = 1$ and $\boldsymbol{Ah}_{1} = \lambda_{1}\boldsymbol{h}_{1}$. For $k = 1$, $\boldsymbol{H} = [1]$ and $\boldsymbol{\Lambda} = [a_{11}]$ work. For $k \ge 2$, extend $\boldsymbol{h}_{1}$ via Gram–Schmidt to an orthonormal basis $[\boldsymbol{h}_{1}\;\boldsymbol{Q}_{2}] \in \mathbb{R}^{k \times k}$ ($\boldsymbol{Q}_{2} \in \mathbb{R}^{k \times (k-1)}$, $\boldsymbol{Q}_{2}^{\prime}\boldsymbol{h}_{1} = \boldsymbol{0}$, $\boldsymbol{Q}_{2}^{\prime}\boldsymbol{Q}_{2} = \boldsymbol{I}_{k-1}$). Then $\boldsymbol{Q}_{2}^{\prime}\boldsymbol{Ah}_{1} = \lambda_{1}\boldsymbol{Q}_{2}^{\prime}\boldsymbol{h}_{1} = \boldsymbol{0}$ and $\boldsymbol{h}_{1}^{\prime}\boldsymbol{AQ}_{2} = (\boldsymbol{Q}_{2}^{\prime}\boldsymbol{Ah}_{1})^{\prime} = \boldsymbol{0}^{\prime}$, so $[\boldsymbol{h}_{1}\;\boldsymbol{Q}_{2}]^{\prime}\boldsymbol{A}[\boldsymbol{h}_{1}\;\boldsymbol{Q}_{2}] = \operatorname{diag}(\lambda_{1}, \boldsymbol{A}_{2})$ where $\boldsymbol{A}_{2} := \boldsymbol{Q}_{2}^{\prime}\boldsymbol{AQ}_{2} \in \mathbb{R}^{(k-1) \times (k-1)}$ is real symmetric. By the induction hypothesis, $\boldsymbol{A}_{2} = \boldsymbol{U}_{2}\boldsymbol{\Lambda}_{2}\boldsymbol{U}_{2}^{\prime}$ with $\boldsymbol{U}_{2}^{\prime}\boldsymbol{U}_{2} = \boldsymbol{I}_{k-1}$ and real diagonal $\boldsymbol{\Lambda}_{2}$; setting $\boldsymbol{H} := [\boldsymbol{h}_{1}\;\boldsymbol{Q}_{2}\boldsymbol{U}_{2}]$ and $\boldsymbol{\Lambda} := \operatorname{diag}(\lambda_{1}, \boldsymbol{\Lambda}_{2})$ (permuting columns and diagonal entries together into descending order) gives $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{k}$, $\boldsymbol{HH}^{\prime} = \boldsymbol{I}_{k}$ (`Result (A.6 basic properties of matrix inverses)`), and $\boldsymbol{A} = \boldsymbol{H\Lambda H}^{\prime}$.

**Note.** The two paragraphs preceding the theorem state without proof that a real symmetric matrix has real eigenvalues (conventionally ordered $\lambda_{1}\geq \cdots \geq \lambda_{k}$) and mutually orthogonal eigenvectors so $\boldsymbol{H}^{\prime}\boldsymbol{H}=\boldsymbol{I}_{k}$ and $\boldsymbol{H}\boldsymbol{H}^{\prime}=\boldsymbol{I}_{k}$, from which $\boldsymbol{A}=\boldsymbol{H}\Lambda\boldsymbol{H}^{\prime}$ follows via $\boldsymbol{A}\boldsymbol{H}=\boldsymbol{H}\Lambda$. The sentence after the theorem notes the equivalent form $\boldsymbol{H}^{\prime}\boldsymbol{A}\boldsymbol{H}=\Lambda$. Section A.9 Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 462-462; manuscript p. 965.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L899-L940)

---

### Result (A.9 spectral decomposition of a symmetric matrix inverse)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Result (A.6 basic properties of matrix inverses), Theorem A.3

**Regime.** Deterministic; k x k real symmetric invertible matrix A.

**Delivers.** Spectral decomposition A^{-1} = H Lambda^{-1} H' with eigenvectors H and eigenvalues lambda_1^{-1}, ..., lambda_k^{-1}.

**Statement.**
If $\boldsymbol{A}$ is real, symmetric, and invertible, then by the spectral decomposition and the properties of orthonormal matrices, $\boldsymbol{A}^{-1}=\boldsymbol{H}^{\prime-1} \Lambda^{-1} \boldsymbol{H}^{-1}=\boldsymbol{H} \Lambda^{-1} \boldsymbol{H}^{\prime}$. Thus the columns of $\boldsymbol{H}$ are also the eigenvectors of $\boldsymbol{A}^{-1}$, and its eigenvalues are $\lambda_{1}^{-1}, \lambda_{2}^{-1}, \ldots, \lambda_{k}^{-1}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (complete justification of inverse spectral decomposition): Assume $k \ge 1$ and $\boldsymbol{A} \in \mathbb{R}^{k \times k}$ is real, symmetric, and nonsingular. By `Theorem A.3`, $\boldsymbol{A} = \boldsymbol{H\Lambda H}^{\prime}$ with $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{k}$ and real $\boldsymbol{\Lambda} = \operatorname{diag}(\lambda_{1}, \dots, \lambda_{k})$; by item 3 of `Theorem A.2`, nonsingularity of $\boldsymbol{A}$ ensures $\lambda_{i} \ne 0$ for every $i = 1, \dots, k$, so $\boldsymbol{\Lambda}^{-1} := \operatorname{diag}(\lambda_{1}^{-1}, \dots, \lambda_{k}^{-1})$ exists. Applying `Result (A.6 basic properties of matrix inverses)` ($\boldsymbol{H}^{-1} = \boldsymbol{H}^{\prime}$, $(\boldsymbol{H}^{\prime})^{-1} = \boldsymbol{H}$, and reverse-order product inversion) yields $\boldsymbol{A}^{-1} = (\boldsymbol{H}^{\prime})^{-1}\boldsymbol{\Lambda}^{-1}\boldsymbol{H}^{-1} = \boldsymbol{H\Lambda}^{-1}\boldsymbol{H}^{\prime}$, and right-multiplying by $\boldsymbol{H}$ gives $\boldsymbol{A}^{-1}\boldsymbol{H} = \boldsymbol{H\Lambda}^{-1}$, i.e., $\boldsymbol{A}^{-1}\boldsymbol{h}_{i} = \lambda_{i}^{-1}\boldsymbol{h}_{i}$ for $i = 1, \dots, k$ (noting that if $\lambda_{1} \ge \dots \ge \lambda_{k} > 0$, then $\lambda_{k}^{-1} \ge \dots \ge \lambda_{1}^{-1} > 0$ reverses the ordering).

**Note.** The single-paragraph statement includes the algebraic chain $\boldsymbol{A}^{-1}=\boldsymbol{H}^{\prime-1}\Lambda^{-1}\boldsymbol{H}^{-1}=\boldsymbol{H}\Lambda^{-1}\boldsymbol{H}^{\prime}$ directly. Section A.9 Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 466-466; manuscript p. 965.

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L942-L973)

---

### Definition (A.10 positive semi-definite and positive definite matrices)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.4 scalar product vector inner product and orthogonality)

**Statement.**
We say that a $k \times k$ real symmetric square matrix $\boldsymbol{A}$ is **positive semi-definite** if for all $\boldsymbol{c} \neq 0, \boldsymbol{c}^{\prime} \boldsymbol{A} \boldsymbol{c} \geq 0$. This is written as $\boldsymbol{A} \geq 0$. We say that $\boldsymbol{A}$ is **positive definite** if for all $\boldsymbol{c} \neq 0, \boldsymbol{c}^{\prime} \boldsymbol{A} \boldsymbol{c}>0$. This is written as $\boldsymbol{A}>0$.

**Note (addendum).** Mathematical completion: Symmetry $\boldsymbol{A} = \boldsymbol{A}^{\prime}$ is an essential part of this definition (`Matrix.PosSemidef` and `Matrix.PosDef` in `Mathlib` likewise bundle Hermitian symmetry): for an asymmetric matrix $\boldsymbol{M} \in \mathbb{R}^{k \times k}$, $\boldsymbol{c}^{\prime}\boldsymbol{Mc} = \frac{1}{2}\boldsymbol{c}^{\prime}(\boldsymbol{M} + \boldsymbol{M}^{\prime})\boldsymbol{c}$ depends only on $(\boldsymbol{M} + \boldsymbol{M}^{\prime})/2$ (e.g., $\boldsymbol{M} = \bigl[\begin{smallmatrix}1 & 1\\ -1 & 1\end{smallmatrix}\bigr]$ satisfies $\boldsymbol{c}^{\prime}\boldsymbol{Mc} = \|\boldsymbol{c}\|^{2} > 0$ for all $\boldsymbol{c} \ne \boldsymbol{0}$, yet has complex eigenvalues $1 \pm \mathrm{i}$ and violates `Theorem A.4`). Note also that $\boldsymbol{c}^{\prime}\boldsymbol{Ac} \ge 0$ for all $\boldsymbol{c} \ne \boldsymbol{0}$ is equivalent to $\boldsymbol{c}^{\prime}\boldsymbol{Ac} \ge 0$ for all $\boldsymbol{c} \in \mathbb{R}^{k}$ since $\boldsymbol{0}^{\prime}\boldsymbol{A}\boldsymbol{0} = 0$, and induces the Loewner partial order on symmetric $k \times k$ matrices via $\boldsymbol{A} \ge \boldsymbol{B} \iff \boldsymbol{A} - \boldsymbol{B} \ge 0$ and $\boldsymbol{A} > \boldsymbol{B} \iff \boldsymbol{A} - \boldsymbol{B} > 0$ (Horn and Johnson (2012, Definition 7.7.1)).

**Note.** Section A.10 Positive Definite Matrices. Source passage: Appendix_A/Appendix_A.md, lines 470-470; manuscript p. 965.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Theorem A.4

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.6 Moore-Penrose generalized inverse), Definition (A.9 characteristic equation eigenvalues and eigenvectors), Definition (A.10 positive semi-definite and positive definite matrices), Theorem A.3

**Regime.** Deterministic; k x k real symmetric positive semi-definite or positive definite matrix A (and conformable matrix G with B >= 0 or B > 0 in part 1).

**Delivers.** Congruence preservation, invertibility, eigenvalue characterizations, rank, inverse, and Moore-Penrose generalized inverse of positive semi-definite and positive definite matrices.

**Statement.**
**Theorem A.4** Properties of positive semi-definite matrices

1. If $\boldsymbol{A}=\boldsymbol{G}^{\prime} \boldsymbol{B} \boldsymbol{G}$ with $\boldsymbol{B} \geq 0$ and some matrix $\boldsymbol{G}$ then $\boldsymbol{A}$ is positive semi-definite. (For any $\boldsymbol{c} \neq 0, \boldsymbol{c}^{\prime} \boldsymbol{A} \boldsymbol{c}=$ $\alpha^{\prime} \boldsymbol{B} \alpha \geq 0$ where $\alpha=\boldsymbol{G} \boldsymbol{c}$.) If $\boldsymbol{G}$ has full column rank and $\boldsymbol{B}>0$ then $\boldsymbol{A}$ is positive definite.
2. If $\boldsymbol{A}$ is positive definite then $\boldsymbol{A}$ is non-singular and $\boldsymbol{A}^{-1}$ exists. Furthermore, $\boldsymbol{A}^{-1}>0$.
3. $\boldsymbol{A}>0$ if and only if it is symmetric and all its eigenvalues are positive.
4. By the spectral decomposition, $\boldsymbol{A}=\boldsymbol{H} \Lambda \boldsymbol{H}^{\prime}$ where $\boldsymbol{H}^{\prime} \boldsymbol{H}=\boldsymbol{I}_{k}$ and $\Lambda$ is diagonal with non-negative diagonal elements. All diagonal elements of $\boldsymbol{\Lambda}$ are strictly positive if (and only if) $\boldsymbol{A}>0$.
5. The rank of $\boldsymbol{A}$ equals the number of strictly positive eigenvalues.
6. If $\boldsymbol{A}>0$ then $\boldsymbol{A}^{-1}=\boldsymbol{H} \Lambda^{-1} \boldsymbol{H}^{\prime}$.
7. If $\boldsymbol{A} \geq 0$ and $\operatorname{rank}(\boldsymbol{A})=r \leq k$ then the Moore-Penrose generalized inverse of $\boldsymbol{A}$ is $\boldsymbol{A}^{-}=\boldsymbol{H} \boldsymbol{\Lambda}^{-} \boldsymbol{H}^{\prime}$ where $\boldsymbol{\Lambda}^{-}=\operatorname{diag}\left(\lambda_{1}^{-1}, \lambda_{2}^{-1}, \ldots, \lambda_{r}^{-1}, 0, \ldots, 0\right)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (exact hypotheses and omitted proofs of all 7 PSD/PD properties): In part 1 let $\boldsymbol{B} \in \mathbb{R}^{m \times m}$ be symmetric and $\boldsymbol{G} \in \mathbb{R}^{m \times k}$; in parts 4 and 5 assume $\boldsymbol{A} \ge 0$ ($\boldsymbol{A} = -\boldsymbol{I}_{k}$ is symmetric of rank $k$ with zero positive eigenvalues); in part 7 order the eigenvalues as $\lambda_{1} \ge \dots \ge \lambda_{r} > 0 = \lambda_{r+1} = \dots = \lambda_{k}$ (Horn and Johnson (2012, Observation 7.1.8), Horn and Johnson (2012, Theorem 7.2.1), and Magnus and Neudecker (2019, Theorem 1.8)). *Proofs*: (1) Since $\boldsymbol{B} = \boldsymbol{B}^{\prime}$, $\boldsymbol{A}^{\prime} = (\boldsymbol{G}^{\prime}\boldsymbol{BG})^{\prime} = \boldsymbol{G}^{\prime}\boldsymbol{B}^{\prime}\boldsymbol{G} = \boldsymbol{A}$ is symmetric, and $\boldsymbol{c}^{\prime}\boldsymbol{Ac} = (\boldsymbol{Gc})^{\prime}\boldsymbol{B}(\boldsymbol{Gc}) \ge 0$ gives $\boldsymbol{A} \ge 0$; if $\operatorname{rank}(\boldsymbol{G}) = k$ (full column rank, so $\boldsymbol{c} \ne \boldsymbol{0} \implies \boldsymbol{Gc} \ne \boldsymbol{0}$) and $\boldsymbol{B} > 0$, then $\boldsymbol{c}^{\prime}\boldsymbol{Ac} > 0$ for all $\boldsymbol{c} \ne \boldsymbol{0}$, giving $\boldsymbol{A} > 0$ (dropping full column rank fails at $\boldsymbol{G} = \boldsymbol{0}$). (3 & 4) For any symmetric $\boldsymbol{A} \in \mathbb{R}^{k \times k}$, `Theorem A.3` gives $\boldsymbol{A} = \boldsymbol{H\Lambda H}^{\prime}$ with $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{HH}^{\prime} = \boldsymbol{I}_{k}$ and real $\boldsymbol{\Lambda} = \operatorname{diag}(\lambda_{1}, \dots, \lambda_{k})$. Setting $\boldsymbol{y} := \boldsymbol{H}^{\prime}\boldsymbol{c}$ ($\boldsymbol{c} \ne \boldsymbol{0} \iff \boldsymbol{y} \ne \boldsymbol{0}$) gives $\boldsymbol{c}^{\prime}\boldsymbol{Ac} = \sum_{i=1}^{k} \lambda_{i}y_{i}^{2}$: evaluating at $\boldsymbol{c} = \boldsymbol{h}_{i}$ ($\boldsymbol{y} = \boldsymbol{e}_{i}$) gives $\lambda_{i} = \boldsymbol{h}_{i}^{\prime}\boldsymbol{Ah}_{i} \ge 0$ when $\boldsymbol{A} \ge 0$ (and $\lambda_{i} > 0$ when $\boldsymbol{A} > 0$), while conversely $\lambda_{i} \ge 0$ (resp. $\lambda_{i} > 0$) for all $i$ implies $\sum_{i=1}^{k} \lambda_{i}y_{i}^{2} \ge 0$ (resp. $\ge (\min_{i}\lambda_{i})\|\boldsymbol{y}\|^{2} > 0$ for $\boldsymbol{c} \ne \boldsymbol{0}$). (2 & 6) If $\boldsymbol{A} > 0$, part 3 gives $\lambda_{i} > 0$ for all $i$, so $\boldsymbol{A}$ is nonsingular (`Theorem A.2` item 3), `Result (A.9 spectral decomposition of a symmetric matrix inverse)` gives $\boldsymbol{A}^{-1} = \boldsymbol{H\Lambda}^{-1}\boldsymbol{H}^{\prime}$, and since $\boldsymbol{A}^{-1}$ is symmetric with eigenvalues $\lambda_{i}^{-1} > 0$, part 3 gives $\boldsymbol{A}^{-1} > 0$. (5) For $\boldsymbol{A} \ge 0$, nonsingularity of $\boldsymbol{H}$ and $\boldsymbol{H}^{\prime}$ implies $\operatorname{rank}(\boldsymbol{A}) = \operatorname{rank}(\boldsymbol{H\Lambda H}^{\prime}) = \operatorname{rank}(\boldsymbol{\Lambda})$ (since $\boldsymbol{H\Lambda H}^{\prime}\boldsymbol{x} = \boldsymbol{0} \iff \boldsymbol{\Lambda}(\boldsymbol{H}^{\prime}\boldsymbol{x}) = \boldsymbol{0}$), which equals the count of non-zero—hence strictly positive, as $\lambda_{i} \ge 0$—eigenvalues. (7) With $\lambda_{1} \ge \dots \ge \lambda_{r} > 0 = \lambda_{r+1} = \dots = \lambda_{k}$ and $\boldsymbol{D}_{r} := \operatorname{diag}(\boldsymbol{I}_{r}, \boldsymbol{0}_{k-r}) = \boldsymbol{\Lambda\Lambda}^{-} = \boldsymbol{\Lambda}^{-}\boldsymbol{\Lambda}$, setting $\boldsymbol{X} := \boldsymbol{H\Lambda}^{-}\boldsymbol{H}^{\prime}$ gives symmetric $\boldsymbol{AX} = \boldsymbol{XA} = \boldsymbol{HD}_{r}\boldsymbol{H}^{\prime}$, $\boldsymbol{AXA} = \boldsymbol{HD}_{r}\boldsymbol{\Lambda H}^{\prime} = \boldsymbol{H\Lambda H}^{\prime} = \boldsymbol{A}$, and $\boldsymbol{XAX} = \boldsymbol{HD}_{r}\boldsymbol{\Lambda}^{-}\boldsymbol{H}^{\prime} = \boldsymbol{X}$, satisfying all four equations of `Definition (A.6 Moore-Penrose generalized inverse)`, so $\boldsymbol{A}^{-} = \boldsymbol{H\Lambda}^{-}\boldsymbol{H}^{\prime}$ by uniqueness.

**Note.** Part 1 includes the parenthetical quadratic-form verification $\boldsymbol{c}^{\prime}\boldsymbol{A}\boldsymbol{c}=\boldsymbol{\alpha}^{\prime}\boldsymbol{B}\boldsymbol{\alpha}\geq 0$ with $\boldsymbol{\alpha}=\boldsymbol{G}\boldsymbol{c}$. Section A.10 Positive Definite Matrices. Source passage: Appendix_A/Appendix_A.md, lines 474-482; manuscript p. 965.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1024-L1215)

---

### Definition (A.11 idempotent matrix)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.4 matrix multiplication)

**Statement.**
A $k \times k$ square matrix $\boldsymbol{A}$ is **idempotent** if $\boldsymbol{A} \boldsymbol{A}=\boldsymbol{A}$. When $k=1$ the only idempotent numbers are 1 and 0 . For $k>1$ there are many possibilities. For example, the following matrix is idempotent

$$
\boldsymbol{A}=\left[\begin{array}{cc}
1 / 2 & -1 / 2 \\
-1 / 2 & 1 / 2
\end{array}\right] .
$$

**Note.** Section A.11 Idempotent Matrices. Source passage: Appendix_A/Appendix_A.md, lines 486-493; manuscript p. 965.

---

### Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)

**Depends on:** Definition (A.5 trace), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.10 positive semi-definite and positive definite matrices), Definition (A.11 idempotent matrix), Theorem A.2, Theorem A.3, Theorem A.4

**Regime.** Deterministic; k x k real symmetric idempotent matrix A of rank r.

**Delivers.** Eigenvalues in {0, 1} with r ones and k - r zeros, block spectral representation (A.4), tr(A) = rank(A), and positive semi-definiteness.

**Statement.**
If $\boldsymbol{A}$ is idempotent and symmetric with rank $r$ then it has $r$ eigenvalues which equal 1 and $k-r$ eigenvalues which equal 0 .

Thus the spectral decomposition of an idempotent matrix $\boldsymbol{A}$ takes the form

$$
\boldsymbol{A}=\boldsymbol{H}\left[\begin{array}{cc}
\boldsymbol{I}_{r} & 0 \\
0 & 0_{k-r}
\end{array}\right] \boldsymbol{H}^{\prime} \tag{A.4}
$$

with $\boldsymbol{H}^{\prime} \boldsymbol{H}=\boldsymbol{I}_{k}$. Additionally, $\operatorname{tr}(\boldsymbol{A})=\operatorname{rank}(\boldsymbol{A})$ and $\boldsymbol{A}$ is positive semi-definite.

**Proof.**
To see this, by the spectral decomposition we can write $\boldsymbol{A}=\boldsymbol{H} \Lambda \boldsymbol{H}^{\prime}$ where $\boldsymbol{H}$ is orthonormal and $\Lambda$ contains the eigenvalues. Then

$$
\boldsymbol{A}=\boldsymbol{A} \boldsymbol{A}=\boldsymbol{H} \Lambda \boldsymbol{H}^{\prime} \boldsymbol{H} \Lambda \boldsymbol{H}^{\prime}=\boldsymbol{H} \Lambda^{2} \boldsymbol{H}^{\prime} .
$$

We deduce that $\Lambda^{2}=\Lambda$ and $\lambda_{i}^{2}=\lambda_{i}$ for $i=1, \ldots, k$. Hence each $\lambda_{i}$ must equal either 0 or 1. Since the rank of $\boldsymbol{A}$ is $r$, and the rank equals the number of positive eigenvalues, it follows that

$$
\Lambda=\left[\begin{array}{cc}
\boldsymbol{I}_{r} & 0 \\
0 & 0_{k-r}
\end{array}\right] .
$$

**Note (addendum).** Mathematical completion (audit of proof and distinction between symmetric and general idempotents): Assume $k \ge 1$ and symmetric idempotent $\boldsymbol{A} \in \mathbb{R}^{k \times k}$ ($\boldsymbol{A} = \boldsymbol{A}^{\prime} = \boldsymbol{A}^{2}$) of rank $r \in \{0, \dots, k\}$. In the printed proof, deducing $\boldsymbol{\Lambda}^{2} = \boldsymbol{\Lambda}$ from $\boldsymbol{H\Lambda H}^{\prime} = \boldsymbol{H\Lambda}^{2}\boldsymbol{H}^{\prime}$ uses left-multiplication by $\boldsymbol{H}^{\prime}$ and right-multiplication by $\boldsymbol{H}$ with $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{k}$; permuting the $r$ unit eigenvalues to the first $r$ positions yields (A.4), $\boldsymbol{A} = \boldsymbol{A}^{\prime}\boldsymbol{A}$ gives $\boldsymbol{c}^{\prime}\boldsymbol{A}\boldsymbol{c} = \|\boldsymbol{A}\boldsymbol{c}\|^{2} \ge 0$ for every $\boldsymbol{c}$, so $\boldsymbol{A} \ge 0$, and item 2 of `Theorem A.2` gives $\operatorname{tr}(\boldsymbol{A}) = \sum_{i=1}^{k} \lambda_{i} = r = \operatorname{rank}(\boldsymbol{A})$. Crucially, $\lambda_{i} \in \{0, 1\}$ and $\operatorname{tr}(\boldsymbol{A}) = \operatorname{rank}(\boldsymbol{A})$ hold for **every** idempotent matrix $\boldsymbol{A} = \boldsymbol{A}^{2} \in \mathbb{R}^{k \times k}$ *without* assuming symmetry (Magnus and Neudecker (2019, Theorem 1.21)): every $\boldsymbol{x} \in \mathbb{R}^{k}$ decomposes as $\boldsymbol{x} = \boldsymbol{Ax} + (\boldsymbol{I}_{k} - \boldsymbol{A})\boldsymbol{x} \in \operatorname{col}(\boldsymbol{A}) + \ker(\boldsymbol{A})$, and if $\boldsymbol{z} = \boldsymbol{Ay} \in \operatorname{col}(\boldsymbol{A}) \cap \ker(\boldsymbol{A})$ then $\boldsymbol{z} = \boldsymbol{Ay} = \boldsymbol{A}^{2}\boldsymbol{y} = \boldsymbol{Az} = \boldsymbol{0}$, so $\mathbb{R}^{k} = \operatorname{col}(\boldsymbol{A}) \oplus \ker(\boldsymbol{A})$; concatenating a basis of $\operatorname{col}(\boldsymbol{A})$ ($\boldsymbol{Ap}_{j} = \boldsymbol{p}_{j}$, $1 \le j \le r$) with a basis of $\ker(\boldsymbol{A})$ ($\boldsymbol{Ap}_{j} = \boldsymbol{0}$, $r < j \le k$) forms a nonsingular $\boldsymbol{P}$ with $\boldsymbol{P}^{-1}\boldsymbol{AP} = \operatorname{diag}(\boldsymbol{I}_{r}, \boldsymbol{0}_{k-r})$, whence $\operatorname{tr}(\boldsymbol{A}) = \operatorname{tr}(\boldsymbol{P}^{-1}\boldsymbol{AP}) = r = \operatorname{rank}(\boldsymbol{A})$. Symmetry $\boldsymbol{A} = \boldsymbol{A}^{\prime}$ is needed specifically for *orthogonal* diagonalizability ($\operatorname{col}(\boldsymbol{A}) \perp \ker(\boldsymbol{A})$) and positive semi-definiteness $\boldsymbol{A} \ge 0$.

**Note.** The derivation ('To see this, ...') sits between the opening eigenvalue claim and the concluding representation (A.4). Section A.11 Idempotent Matrices. Source passage: Appendix_A/Appendix_A.md, lines 495-495, 511-520; proof lines 496-509; manuscript p. 966.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1233-L1300). Also: [`result_A_11_spectral_decomposition_trace_symmetric_eigenvalues`](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1302-L1316)

---

### Result (A.11 Moore-Penrose generalized inverse of a symmetric idempotent matrix)

**Depends on:** Definition (A.6 Moore-Penrose generalized inverse), Definition (A.11 idempotent matrix)

**Regime.** Deterministic; k x k symmetric idempotent matrix A with rank r < k.

**Delivers.** Identity A^{-} = A for the Moore-Penrose generalized inverse of a symmetric idempotent matrix.

**Statement.**
If $\boldsymbol{A}$ is idempotent and symmetric with rank $r<k$ then it does not possess an inverse, but its Moore-Penrose generalized inverse takes the simple form $\boldsymbol{A}^{-}=\boldsymbol{A}$.

**Proof.**
This can be verified by checking the conditions for the Moore-Penrose generalized inverse , for example $\boldsymbol{A} \boldsymbol{A}^{-} \boldsymbol{A}=\boldsymbol{A} \boldsymbol{A} \boldsymbol{A}=\boldsymbol{A}$.

**Note (addendum).** Mathematical completion: Checking all four conditions of `Definition (A.6 Moore-Penrose generalized inverse)` for $\boldsymbol{A} = \boldsymbol{A}^{\prime} = \boldsymbol{A}^{2} \in \mathbb{R}^{k \times k}$ (which also holds at $r = k$, where $\boldsymbol{A} = \boldsymbol{I}_{k}$ and $\boldsymbol{A}^{-} = \boldsymbol{A}^{-1} = \boldsymbol{I}_{k}$; Magnus and Neudecker (2019, Theorem 2.5)): setting $\boldsymbol{X} := \boldsymbol{A}$ gives (1) $\boldsymbol{AXA} = \boldsymbol{A}^{3} = \boldsymbol{A}$, (2) $\boldsymbol{XAX} = \boldsymbol{A}^{3} = \boldsymbol{A} = \boldsymbol{X}$, (3) $(\boldsymbol{AX})^{\prime} = (\boldsymbol{A}^{2})^{\prime} = \boldsymbol{A}^{\prime} = \boldsymbol{A} = \boldsymbol{AX}$, and (4) $(\boldsymbol{XA})^{\prime} = \boldsymbol{A} = \boldsymbol{XA}$, so $\boldsymbol{A}^{-} = \boldsymbol{A}$ by uniqueness. Symmetry cannot be dropped: for the non-symmetric idempotent $\boldsymbol{A} = \bigl[\begin{smallmatrix}1 & 1\\ 0 & 0\end{smallmatrix}\bigr]$, $\boldsymbol{X} = \boldsymbol{A}$ violates $(\boldsymbol{AX})^{\prime} = \boldsymbol{AX}$ since $\boldsymbol{A}^{\prime} \ne \boldsymbol{A}$, and instead $\boldsymbol{A}^{-} = \bigl[\begin{smallmatrix}1/2 & 0\\ 1/2 & 0\end{smallmatrix}\bigr] \ne \boldsymbol{A}$.

**Note.** The sentence immediately following the claim verifies the Moore-Penrose conditions. Section A.11 Idempotent Matrices. Source passage: Appendix_A/Appendix_A.md, lines 522-522; proof lines 523-523; manuscript p. 966.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1318-L1330)

---

### Result (A.11 quadratic form bounds for idempotent matrices)

**Depends on:** Definition (A.10 positive semi-definite and positive definite matrices), Definition (A.11 idempotent matrix), Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)

**Regime.** Deterministic; k x k idempotent matrix A (implicitly symmetric in the proof) and conformable k x 1 vector c.

**Delivers.** Idempotence of I - A and quadratic-form bounds c'Ac <= c'c and c'(I - A)c <= c'c in (A.5)-(A.6).

**Statement.**
If $\boldsymbol{A}$ is idempotent then $\boldsymbol{I}-\boldsymbol{A}$ is also idempotent.

One useful fact is that if $\boldsymbol{A}$ is idempotent then for any conformable vector $\boldsymbol{c}$,

$$
\begin{aligned}
\boldsymbol{c}^{\prime} \boldsymbol{A} \boldsymbol{c} & \leq \boldsymbol{c}^{\prime} \boldsymbol{c}  \tag{A.5}
\end{aligned}
$$

$$
\begin{aligned}
\boldsymbol{c}^{\prime}(\boldsymbol{I}-\boldsymbol{A}) \boldsymbol{c} & \leq \boldsymbol{c}^{\prime} \boldsymbol{c} \tag{A.6}
\end{aligned}
$$

**Proof.**
To see this, note that

$$
\boldsymbol{c}^{\prime} \boldsymbol{c}=\boldsymbol{c}^{\prime} \boldsymbol{A} \boldsymbol{c}+\boldsymbol{c}^{\prime}(\boldsymbol{I}-\boldsymbol{A}) \boldsymbol{c} .
$$

Since $\boldsymbol{A}$ and $\boldsymbol{I}-\boldsymbol{A}$ are idempotent they are both positive semi-definite, so both $\boldsymbol{c}^{\prime} \boldsymbol{A} \boldsymbol{c}$ and $\boldsymbol{c}^{\prime}(\boldsymbol{I}-\boldsymbol{A}) \boldsymbol{c}$ are non-negative. Thus they must satisfy (A.5)-(A.6).

**Note (addendum).** The statement and its derivation assume only that $\boldsymbol{A}$ is idempotent, omitting symmetry. Without $\boldsymbol{A}=\boldsymbol{A}^{\prime}$, an idempotent matrix need not satisfy $\boldsymbol{c}^{\prime}\boldsymbol{A}\boldsymbol{c}\geq 0$ or $\boldsymbol{c}^{\prime}\boldsymbol{A}\boldsymbol{c}\leq \boldsymbol{c}^{\prime}\boldsymbol{c}$ (for example, $\boldsymbol{A}=\bigl[\begin{smallmatrix}1 & 2\\ 0 & 0\end{smallmatrix}\bigr]$ satisfies $\boldsymbol{A}^2=\boldsymbol{A}$ yet gives $\boldsymbol{c}^{\prime}\boldsymbol{A}\boldsymbol{c}=3>2=\boldsymbol{c}^{\prime}\boldsymbol{c}$ and $\boldsymbol{c}^{\prime}(\boldsymbol{I}-\boldsymbol{A})\boldsymbol{c}=-1<0$ for $\boldsymbol{c}=(1,1)^{\prime}$).

**Note (addendum).** Mathematical completion: First, idempotence of $\boldsymbol{I}_{k} - \boldsymbol{A}$ holds for *any* idempotent $\boldsymbol{A} \in \mathbb{R}^{k \times k}$ ($\boldsymbol{A}^{2} = \boldsymbol{A}$) without symmetry: $(\boldsymbol{I}_{k} - \boldsymbol{A})^{2} = \boldsymbol{I}_{k} - \boldsymbol{A} - \boldsymbol{A} + \boldsymbol{A}^{2} = \boldsymbol{I}_{k} - \boldsymbol{A}$ (with $\operatorname{rank}(\boldsymbol{I}_{k} - \boldsymbol{A}) = \operatorname{tr}(\boldsymbol{I}_{k} - \boldsymbol{A}) = k - \operatorname{rank}(\boldsymbol{A})$). Second, under the added symmetry hypothesis $\boldsymbol{A} = \boldsymbol{A}^{\prime}$ required for (A.5)–(A.6) (see addendum), $(\boldsymbol{I}_{k} - \boldsymbol{A})^{\prime} = \boldsymbol{I}_{k} - \boldsymbol{A}$ is also symmetric idempotent, so `Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)` gives $\boldsymbol{A} \ge 0$ and $\boldsymbol{I}_{k} - \boldsymbol{A} \ge 0$; indeed, $\boldsymbol{c}^{\prime}\boldsymbol{Ac} = \boldsymbol{c}^{\prime}\boldsymbol{A}^{\prime}\boldsymbol{Ac} = \|\boldsymbol{Ac}\|^{2} \ge 0$ and $\boldsymbol{c}^{\prime}(\boldsymbol{I}_{k} - \boldsymbol{A})\boldsymbol{c} = \|(\boldsymbol{I}_{k} - \boldsymbol{A})\boldsymbol{c}\|^{2} \ge 0$, so the orthogonal Pythagorean decomposition $\|\boldsymbol{c}\|^{2} = \|\boldsymbol{Ac}\|^{2} + \|(\boldsymbol{I}_{k} - \boldsymbol{A})\boldsymbol{c}\|^{2}$ yields $0 \le \boldsymbol{c}^{\prime}\boldsymbol{Ac} \le \boldsymbol{c}^{\prime}\boldsymbol{c}$ (with equality on the right iff $\boldsymbol{c} \in \operatorname{col}(\boldsymbol{A})$) and $0 \le \boldsymbol{c}^{\prime}(\boldsymbol{I}_{k} - \boldsymbol{A})\boldsymbol{c} \le \boldsymbol{c}^{\prime}\boldsymbol{c}$ (with equality on the right iff $\boldsymbol{c} \in \ker(\boldsymbol{A})$).

**Note.** The derivation ('To see this, note that ...') immediately follows (A.5)-(A.6). Section A.11 Idempotent Matrices. Source passage: Appendix_A/Appendix_A.md, lines 525-539; proof lines 541-547; manuscript p. 966.

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1332-L1365). Also: [`result_A_11_quadratic_form_bounds_idempotent_eq`](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1367-L1411)

---

### Definition (A.12 singular values)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.9 characteristic equation eigenvalues and eigenvectors), Definition (A.10 positive semi-definite and positive definite matrices)

**Statement.**
The **singular values** $\sigma_{j}$ of a $k \times r$ real matrix $\boldsymbol{A}$ are the positive square roots of the eigenvalues of $\boldsymbol{A}^{\prime} \boldsymbol{A}$. Thus for $j=1, \ldots, r$

$$
\sigma_{j}=\sqrt{\lambda_{j}\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)} .
$$

Since $\boldsymbol{A}^{\prime} \boldsymbol{A}$ is positive semi-definite its eigenvalues are non-negative. Thus singular values are always real and non-negative.

The non-zero singular values of $\boldsymbol{A}$ and $\boldsymbol{A}^{\prime}$ are the same. The number of non-zero singular values equals the rank of $\boldsymbol{A}$.

When $\boldsymbol{A}$ is positive semi-definite then the singular values of $\boldsymbol{A}$ correspond to its eigenvalues.

It is convention to write the singular values in decending order $\sigma_{1} \geq \sigma_{2} \geq \cdots \geq \sigma_{r}$.

**Note (addendum).** Mathematical completion (proofs of the four stated singular-value properties): Let $\boldsymbol{A} \in \mathbb{R}^{k \times r}$ ($k, r \ge 1$; note that defining $r$ singular values via $\boldsymbol{A}^{\prime}\boldsymbol{A} \in \mathbb{R}^{r \times r}$ automatically includes at least $r - k$ zeros whenever $r > k$, whereas many texts index only $1 \le j \le \min(k, r)$; Horn and Johnson (2012, Section 2.6)). (1) *Non-negativity*: By item 1 of `Theorem A.4` with $\boldsymbol{B} = \boldsymbol{I}_{k}$ and $\boldsymbol{G} = \boldsymbol{A}$, $\boldsymbol{A}^{\prime}\boldsymbol{A} \ge 0$, so item 4 of `Theorem A.4` gives $\lambda_{j}(\boldsymbol{A}^{\prime}\boldsymbol{A}) \ge 0$ and $\sigma_{j} := \sqrt{\lambda_{j}(\boldsymbol{A}^{\prime}\boldsymbol{A})} \in [0, \infty)$. (2) *Equality of non-zero singular values of $\boldsymbol{A}$ and $\boldsymbol{A}^{\prime}$*: By item 4 of `Theorem A.2`, $\boldsymbol{A}^{\prime}\boldsymbol{A} \in \mathbb{R}^{r \times r}$ and $\boldsymbol{AA}^{\prime} \in \mathbb{R}^{k \times k}$ share the exact same strictly positive eigenvalues with identical multiplicities, so their positive square roots coincide. (3) *Rank equals count of non-zero singular values*: Since $\boldsymbol{A}^{\prime}\boldsymbol{Ax} = \boldsymbol{0} \implies \|\boldsymbol{Ax}\|^{2} = \boldsymbol{x}^{\prime}\boldsymbol{A}^{\prime}\boldsymbol{Ax} = 0 \implies \boldsymbol{Ax} = \boldsymbol{0}$, $\ker(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \ker(\boldsymbol{A})$ and $\operatorname{rank}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \operatorname{rank}(\boldsymbol{A})$ (`Definition (A.6 matrix rank nonsingularity and inverse)`); by item 5 of `Theorem A.4` applied to $\boldsymbol{A}^{\prime}\boldsymbol{A} \ge 0$, $\operatorname{rank}(\boldsymbol{A}^{\prime}\boldsymbol{A})$ equals the number of strictly positive eigenvalues of $\boldsymbol{A}^{\prime}\boldsymbol{A}$, i.e., the number of $\sigma_{j} > 0$. (4) *Positive semi-definite case*: If $\boldsymbol{A} \in \mathbb{R}^{k \times k}$ satisfies $\boldsymbol{A} \ge 0$, `Theorem A.3` and `Theorem A.4` give $\boldsymbol{A} = \boldsymbol{H\Lambda H}^{\prime}$ with $\lambda_{j}(\boldsymbol{A}) \ge 0$, so $\boldsymbol{A}^{\prime}\boldsymbol{A} = \boldsymbol{A}^{2} = \boldsymbol{H\Lambda}^{2}\boldsymbol{H}^{\prime}$ has eigenvalues $\lambda_{j}(\boldsymbol{A})^{2}$ and $\sigma_{j} = \sqrt{\lambda_{j}(\boldsymbol{A})^{2}} = \lambda_{j}(\boldsymbol{A})$ (for symmetric indefinite $\boldsymbol{A}$, $\sigma_{j}$ are $|\lambda_{j}(\boldsymbol{A})|$ sorted in descending order).

**Note.** Records that singular values are real and non-negative, that $\boldsymbol{A}$ and $\boldsymbol{A}^{\prime}$ share the same non-zero singular values whose count equals $\operatorname{rank}(\boldsymbol{A})$, and that for $\boldsymbol{A}\geq 0$ the singular values equal the eigenvalues. Section A.12 Singular Values. Source passage: Appendix_A/Appendix_A.md, lines 551-563; manuscript p. 966.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.13 eigendecomposition)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.9 characteristic equation eigenvalues and eigenvectors)

**Regime.** Deterministic; k x k real matrix A with distinct eigenvalues.

**Delivers.** Diagonalization A = P Lambda P^{-1} (equivalently P^{-1} A P = Lambda) with nonsingular eigenvector matrix P.

**Statement.**
**Eigendecomposition**: If $\boldsymbol{A}$ is $k \times k$ and has distinct eigenvalues there exists a nonsingular matrix $\boldsymbol{P}$ such that $\boldsymbol{A}=\boldsymbol{P} \Lambda \boldsymbol{P}^{-1}$ and $\boldsymbol{P}^{-1} \boldsymbol{A} \boldsymbol{P}=\Lambda$. The columns of $\boldsymbol{P}$ are the eigenvectors. $\Lambda$ is diagonal with the eigenvalues on the diagonal.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (complex-field caveat and omitted proof of diagonalizability under distinct eigenvalues): Although Section A.13 opens by stating that the listed decompositions apply to real matrices $\boldsymbol{A} \in \mathbb{R}^{k \times k}$, when $\boldsymbol{A}$ has distinct *complex* eigenvalues its diagonalizing factors $\boldsymbol{P}, \boldsymbol{\Lambda}$ must in general be complex ($\boldsymbol{P}, \boldsymbol{\Lambda} \in \mathbb{C}^{k \times k}$; e.g., $\boldsymbol{A} = \bigl[\begin{smallmatrix}0 & -1\\ 1 & 0\end{smallmatrix}\bigr] \in \mathbb{R}^{2 \times 2}$ has distinct eigenvalues $\pm\mathrm{i}$ and no real diagonalization), whereas $\boldsymbol{P}, \boldsymbol{\Lambda} \in \mathbb{R}^{k \times k}$ can be chosen real if and only if all $k$ eigenvalues of $\boldsymbol{A}$ are real (Horn and Johnson (2012, Theorem 1.3.9) and Magnus and Neudecker (2019, Theorem 1.15)). (Distinctness of eigenvalues is sufficient, not necessary, as $\boldsymbol{I}_{k}$ shows, while dropping distinctness allows non-diagonalizable defective matrices such as $\bigl[\begin{smallmatrix}0 & 1\\ 0 & 0\end{smallmatrix}\bigr]$.) *Proof*: Let $\lambda_{1}, \dots, \lambda_{k} \in \mathbb{C}$ be distinct eigenvalues of $\boldsymbol{A}$ with non-zero eigenvectors $\boldsymbol{p}_{j} \ne \boldsymbol{0}$ ($\boldsymbol{Ap}_{j} = \lambda_{j}\boldsymbol{p}_{j}$, taken in $\mathbb{R}^{k}$ when $\lambda_{j} \in \mathbb{R}$). We prove $\boldsymbol{p}_{1}, \dots, \boldsymbol{p}_{m}$ are linearly independent by induction on $m \in \{1, \dots, k\}$ (Horn and Johnson (2012, Lemma 1.3.8)): $m = 1$ holds since $\boldsymbol{p}_{1} \ne \boldsymbol{0}$; given independence for $m - 1$ and $\sum_{j=1}^{m} c_{j}\boldsymbol{p}_{j} = \boldsymbol{0}$, applying $\boldsymbol{A} - \lambda_{m}\boldsymbol{I}_{k}$ gives $\boldsymbol{0} = \sum_{j=1}^{m-1} c_{j}(\lambda_{j} - \lambda_{m})\boldsymbol{p}_{j}$, so the induction hypothesis and $\lambda_{j} - \lambda_{m} \ne 0$ ($j < m$) force $c_{1} = \dots = c_{m-1} = 0$, leaving $c_{m}\boldsymbol{p}_{m} = \boldsymbol{0}$ and thus $c_{m} = 0$. At $m = k$, $\boldsymbol{P} := [\boldsymbol{p}_{1} \cdots \boldsymbol{p}_{k}]$ has rank $k$ and is nonsingular, so $\boldsymbol{AP} = \boldsymbol{P\Lambda}$ yields $\boldsymbol{A} = \boldsymbol{P\Lambda P}^{-1}$ and $\boldsymbol{P}^{-1}\boldsymbol{AP} = \boldsymbol{\Lambda}$.

**Note.** Section A.13 Matrix Decompositions. Source passage: Appendix_A/Appendix_A.md, lines 571-571; manuscript p. 967.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1477-L1544)

---

### Definition (A.13 matrix square root)

**Depends on:** Definition (A.10 positive semi-definite and positive definite matrices)

**Statement.**
**Matrix Square Root**: If $\boldsymbol{A}$ is $k \times k$ and positive definite we can find a matrix $\boldsymbol{B}$ such that $\boldsymbol{A}=\boldsymbol{B} \boldsymbol{B}^{\prime}$. We call $\boldsymbol{B}$ a **matrix square root** of $\boldsymbol{A}$ and is typically written as $\boldsymbol{B}=\boldsymbol{A}^{1 / 2}$.

The matrix $\boldsymbol{B}$ need not be unique. One matrix square root is obtained using the spectral decomposition $\boldsymbol{A}=\boldsymbol{H} \Lambda \boldsymbol{H}^{\prime}$. Then $\boldsymbol{B}=\boldsymbol{H} \Lambda^{1 / 2} \boldsymbol{H}^{\prime}$ is itself symmetric and positive definite and satisfies $\boldsymbol{A}=\boldsymbol{B} \boldsymbol{B}$. Another matrix square root is the Cholesky decomposition, described in Section A.16.

**Note (addendum).** Mathematical completion: Distinguish general *Gram square-root factors* $\boldsymbol{B} \in \mathbb{R}^{k \times k}$ satisfying $\boldsymbol{A} = \boldsymbol{BB}^{\prime}$—which exist for every symmetric positive *semi-definite* $\boldsymbol{A} \ge 0$ (Horn and Johnson (2012, Theorem 7.2.7)) and are non-unique up to right-multiplication by any $k \times k$ orthogonal matrix $\boldsymbol{Q}$ ($\boldsymbol{Q}^{\prime}\boldsymbol{Q} = \boldsymbol{I}_{k} \implies (\boldsymbol{BQ})(\boldsymbol{BQ})^{\prime} = \boldsymbol{BB}^{\prime} = \boldsymbol{A}$)— from the *principal symmetric positive semi-definite square root* $\boldsymbol{A}^{1/2} := \boldsymbol{H\Lambda}^{1/2}\boldsymbol{H}^{\prime}$ (`CFC.sqrt` in `Mathlib`), which is the **unique** symmetric matrix $\boldsymbol{S} \ge 0$ satisfying $\boldsymbol{S}^{2} = \boldsymbol{A}$ (Horn and Johnson (2012, Theorem 7.2.6)). *Uniqueness proof*: If $\boldsymbol{S} \ge 0$ satisfies $\boldsymbol{S}^{2} = \boldsymbol{A}$, write $\boldsymbol{S} = \boldsymbol{UDU}^{\prime}$ with $\boldsymbol{U}^{\prime}\boldsymbol{U} = \boldsymbol{I}_{k}$ and $d_{i} \ge 0$ (`Theorem A.4` item 4), so $\boldsymbol{A} = \boldsymbol{UD}^{2}\boldsymbol{U}^{\prime}$; for any $\boldsymbol{v}$ in the $\mu$-eigenspace of $\boldsymbol{A}$ ($\mu \ge 0$), $0 = \|(\boldsymbol{A} - \mu\boldsymbol{I}_{k})\boldsymbol{v}\|^{2} = \sum_{i=1}^{k}(d_{i}^{2} - \mu)^{2}(\boldsymbol{U}^{\prime}\boldsymbol{v})_{i}^{2}$ forces $d_{i} = \sqrt{\mu}$ wherever $(\boldsymbol{U}^{\prime}\boldsymbol{v})_{i} \ne 0$, whence $\boldsymbol{Sv} = \boldsymbol{UDU}^{\prime}\boldsymbol{v} = \sqrt{\mu}\,\boldsymbol{v} = \boldsymbol{H\Lambda}^{1/2}\boldsymbol{H}^{\prime}\boldsymbol{v}$ on every eigenspace of $\boldsymbol{A}$ and thus on all of $\mathbb{R}^{k}$ (whereas without requiring $\boldsymbol{S} \ge 0$, even $\boldsymbol{I}_{2}$ has infinitely many symmetric square roots $\bigl[\begin{smallmatrix}\cos\theta & \sin\theta\\ \sin\theta & -\cos\theta\end{smallmatrix}\bigr]$).

**Note.** Notes that a matrix square root $\boldsymbol{B}$ satisfying $\boldsymbol{A}=\boldsymbol{B}\boldsymbol{B}^{\prime}$ need not be unique, and exhibits both the symmetric positive definite spectral square root $\boldsymbol{B}=\boldsymbol{H}\Lambda^{1/2}\boldsymbol{H}^{\prime}$ and the Cholesky factor of Section A.16. Section A.13 Matrix Decompositions. Source passage: Appendix_A/Appendix_A.md, lines 573-575; manuscript p. 967.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.13 singular value decomposition)

**Depends on:** Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Definition (A.12 singular values)

**Regime.** Deterministic; k x r real matrix A.

**Delivers.** Singular value decomposition A = U Lambda V' with orthonormal U and V and k x r diagonal singular-value matrix Lambda.

**Statement.**
**Singular Value Decomposition**: If $\boldsymbol{A}$ is $k \times r$ then $\boldsymbol{A}=\boldsymbol{U} \Lambda \boldsymbol{V}^{\prime}$ where $\boldsymbol{U}$ is $k \times k, \boldsymbol{\Lambda}$ is $k \times r$ and $\boldsymbol{V}$ is $r \times r$. $\boldsymbol{U}$ and $\boldsymbol{V}$ are orthonormal ($\boldsymbol{U}^{\prime} \boldsymbol{U}=\boldsymbol{I}_{k}$ and $\boldsymbol{V}^{\prime} \boldsymbol{V}=\boldsymbol{I}_{r}$). $\Lambda$ is a diagonal matrix with the singular values of $\boldsymbol{A}$ on the diagonal.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (rectangular $\boldsymbol{\Lambda}$ structure and omitted proof of SVD): Let $\boldsymbol{A} \in \mathbb{R}^{k \times r}$ ($k, r \ge 1$) have $\operatorname{rank}(\boldsymbol{A}) = m \le \min(k, r)$ (Horn and Johnson (2012, Theorem 2.6.3), Horn and Johnson (2012, Corollary 2.6.7), and Magnus and Neudecker (2019, Theorem 1.16)). Here the $k \times r$ 'diagonal' matrix $\boldsymbol{\Lambda} = (\Lambda_{ij}) \in \mathbb{R}^{k \times r}$ has $\Lambda_{jj} = \sigma_{j}$ for $1 \le j \le \min(k, r)$ ($\sigma_{1} \ge \dots \ge \sigma_{m} > 0 = \sigma_{m+1} = \dots = \sigma_{\min(k, r)}$) and $\Lambda_{ij} = 0$ for all $i \ne j$ (when $r > k$, $\boldsymbol{\Lambda}$ has $r - k$ trailing zero columns corresponding to $\sigma_{k+1} = \dots = \sigma_{r} = 0$). *Proof*: Applying `Theorem A.3` and `Theorem A.4` to $\boldsymbol{A}^{\prime}\boldsymbol{A} \ge 0$ (`Definition (A.12 singular values)`) yields an orthogonal matrix $\boldsymbol{V} = [\boldsymbol{V}_{1}\;\boldsymbol{V}_{2}] \in \mathbb{R}^{r \times r}$ ($\boldsymbol{V}^{\prime}\boldsymbol{V} = \boldsymbol{VV}^{\prime} = \boldsymbol{I}_{r}$, $\boldsymbol{V}_{1} \in \mathbb{R}^{r \times m}$, $\boldsymbol{V}_{2} \in \mathbb{R}^{r \times (r-m)}$) such that $\boldsymbol{V}^{\prime}\boldsymbol{A}^{\prime}\boldsymbol{AV} = \operatorname{diag}(\boldsymbol{\Sigma}_{1}^{2}, \boldsymbol{0}_{(r-m)\times(r-m)})$ where $\boldsymbol{\Sigma}_{1} := \operatorname{diag}(\sigma_{1}, \dots, \sigma_{m}) > 0$ (if $m = 0$, $\boldsymbol{A} = \boldsymbol{0}$, $\boldsymbol{U} = \boldsymbol{I}_{k}$, $\boldsymbol{V} = \boldsymbol{I}_{r}$, $\boldsymbol{\Lambda} = \boldsymbol{0}$ work trivially). First, $\boldsymbol{V}_{2}^{\prime}\boldsymbol{A}^{\prime}\boldsymbol{AV}_{2} = \boldsymbol{0}$ implies $\operatorname{tr}((\boldsymbol{AV}_{2})^{\prime}(\boldsymbol{AV}_{2})) = 0$ and hence $\boldsymbol{AV}_{2} = \boldsymbol{0}_{k \times (r-m)}$. Second, setting $\boldsymbol{U}_{1} := \boldsymbol{AV}_{1}\boldsymbol{\Sigma}_{1}^{-1} \in \mathbb{R}^{k \times m}$ gives $\boldsymbol{U}_{1}^{\prime}\boldsymbol{U}_{1} = \boldsymbol{\Sigma}_{1}^{-1}(\boldsymbol{V}_{1}^{\prime}\boldsymbol{A}^{\prime}\boldsymbol{AV}_{1})\boldsymbol{\Sigma}_{1}^{-1} = \boldsymbol{\Sigma}_{1}^{-1}\boldsymbol{\Sigma}_{1}^{2}\boldsymbol{\Sigma}_{1}^{-1} = \boldsymbol{I}_{m}$; extend $\boldsymbol{U}_{1}$ via Gram–Schmidt to an orthogonal matrix $\boldsymbol{U} = [\boldsymbol{U}_{1}\;\boldsymbol{U}_{2}] \in \mathbb{R}^{k \times k}$ ($\boldsymbol{U}^{\prime}\boldsymbol{U} = \boldsymbol{I}_{k}$). Then $\boldsymbol{U\Lambda V}^{\prime} = [\boldsymbol{U}_{1}\;\boldsymbol{U}_{2}]\bigl[\begin{smallmatrix}\boldsymbol{\Sigma}_{1} & \boldsymbol{0}\\ \boldsymbol{0} & \boldsymbol{0}\end{smallmatrix}\bigr]\bigl[\begin{smallmatrix}\boldsymbol{V}_{1}^{\prime}\\ \boldsymbol{V}_{2}^{\prime}\end{smallmatrix}\bigr] = \boldsymbol{U}_{1}\boldsymbol{\Sigma}_{1}\boldsymbol{V}_{1}^{\prime} = \boldsymbol{AV}_{1}\boldsymbol{V}_{1}^{\prime} = \boldsymbol{A}(\boldsymbol{V}_{1}\boldsymbol{V}_{1}^{\prime} + \boldsymbol{V}_{2}\boldsymbol{V}_{2}^{\prime}) = \boldsymbol{AVV}^{\prime} = \boldsymbol{A}$.

**Note.** Section A.13 Matrix Decompositions. Source passage: Appendix_A/Appendix_A.md, lines 577-577; manuscript p. 967.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1548-L1686)

---

### Result (A.13 Jordan matrix decomposition)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.9 characteristic equation eigenvalues and eigenvectors)

**Regime.** Deterministic; k x k real matrix A.

**Delivers.** Jordan decomposition A = P J P^{-1} with block-diagonal Jordan normal form J and Jordan blocks J_i of the form (A.7).

**Statement.**
**Jordan Matrix Decomposition**: If $\boldsymbol{A}$ is $k \times k$ then $\boldsymbol{A}=\boldsymbol{P} \boldsymbol{J} \boldsymbol{P}^{-1}$ where $\boldsymbol{J}$ takes the **Jordan normal form**. The latter is a block diagonal matrix $\boldsymbol{J}=\operatorname{diag}\left\{\boldsymbol{J}_{1}, \ldots, \boldsymbol{J}_{r}\right\}$ where $r$ is the number of distinct eigenvalues of $\boldsymbol{A}$. The **Jordan blocks** $\boldsymbol{J}_{i}$ are $m_{i} \times m_{i}$ where $m_{i}$ is the multiplicity of $\lambda_{i}$ (number of eigenvalues equalling $\lambda_{i}$ ) and take the form

$$
\boldsymbol{J}_{i}=\left[\begin{array}{ccc}
\lambda_{i} & 1 & 0 \\
0 & \lambda_{i} & 1 \\
0 & 0 & \lambda_{i}
\end{array}\right] \tag{A.7}
$$

illustrated here for $m_{i}=3$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (correction of Jordan block-count statement, complex field requirement, and omitted proof): Two essential mathematical corrections to the printed description (Horn and Johnson (2012, Theorem 3.1.11) and Magnus and Neudecker (2019, Theorem 1.14)): (1) *Multiple Jordan blocks per distinct eigenvalue*: A distinct eigenvalue $\lambda_{i}$ of algebraic multiplicity $m_{i}$ does **not** in general correspond to a single $m_{i} \times m_{i}$ Jordan block of the form (A.7) (counterexample: $\boldsymbol{A} = \boldsymbol{I}_{2}$ has $r = 1$ distinct eigenvalue $\lambda_{1} = 1$ of multiplicity $m_{1} = 2$, yet $\boldsymbol{P}\bigl[\begin{smallmatrix}1 & 1\\ 0 & 1\end{smallmatrix}\bigr]\boldsymbol{P}^{-1} \ne \boldsymbol{I}_{2}$ for every nonsingular $\boldsymbol{P}$); instead, each distinct eigenvalue $\lambda_{i}$ contributes $g_{i} := \dim\ker(\boldsymbol{A} - \lambda_{i}\boldsymbol{I}_{k}) \in \{1, \dots, m_{i}\}$ (its *geometric* multiplicity) Jordan blocks $\boldsymbol{J}_{i,1}, \dots, \boldsymbol{J}_{i,g_{i}}$ of sizes $s_{i,1} + \dots + s_{i,g_{i}} = m_{i}$, each taking the bidiagonal form (A.7) (reducing to $[\lambda_{i}]$ when $s_{i,\ell} = 1$). (2) *Complex factors*: Even for real $\boldsymbol{A} \in \mathbb{R}^{k \times k}$, $\boldsymbol{P}, \boldsymbol{J} \in \mathbb{C}^{k \times k}$ are complex whenever $\boldsymbol{A}$ has non-real eigenvalues (e.g., $\bigl[\begin{smallmatrix}0 & -1\\ 1 & 0\end{smallmatrix}\bigr]$; over $\mathbb{R}$, conjugate pairs instead form $2 \times 2$ blocks $\bigl[\begin{smallmatrix}a & b\\ -b & a\end{smallmatrix}\bigr]$ in the real Jordan form, Horn and Johnson (2012, Theorem 3.4.1.5)). *Proof sketch over $\mathbb{C}$*: Factor $p_{\boldsymbol{A}}(\lambda) = \prod_{i=1}^{r}(\lambda - \lambda_{i})^{m_{i}}$ ($\lambda_{i}$ distinct). Because $q_{i}(t) := \prod_{j \ne i}(t - \lambda_{j})^{m_{j}}$ are globally coprime, Bézout's identity yields polynomials $u_{i}$ with $\sum_{i=1}^{r} u_{i}(t)q_{i}(t) = 1$; by Cayley–Hamilton (Magnus and Neudecker (2019, Theorem 1.10)), $(\boldsymbol{A} - \lambda_{i}\boldsymbol{I}_{k})^{m_{i}}q_{i}(\boldsymbol{A}) = p_{\boldsymbol{A}}(\boldsymbol{A}) = \boldsymbol{0}$, so the commuting projectors $\boldsymbol{E}_{i} := u_{i}(\boldsymbol{A})q_{i}(\boldsymbol{A})$ decompose $\mathbb{C}^{k} = \bigoplus_{i=1}^{r} V_{i}$ into $\boldsymbol{A}$-invariant generalized eigenspaces $V_{i} = \ker((\boldsymbol{A} - \lambda_{i}\boldsymbol{I}_{k})^{m_{i}})$ of dimension $m_{i}$ on which $\boldsymbol{N}_{i} := (\boldsymbol{A} - \lambda_{i}\boldsymbol{I}_{k})|_{V_{i}}$ is nilpotent ($\boldsymbol{N}_{i}^{m_{i}} = \boldsymbol{0}$). On each $V_{i}$, decomposing $\ker(\boldsymbol{N}_{i}^{s})$ step-by-step from $s = m_{i}$ down to $1$ extracts cyclic chains $(\boldsymbol{N}_{i}^{s-1}\boldsymbol{w}, \dots, \boldsymbol{N}_{i}\boldsymbol{w}, \boldsymbol{w})$ in each of which $\boldsymbol{N}_{i} + \lambda_{i}\boldsymbol{I}$ has the matrix (A.7), uniquely up to block order since the number of blocks of size $\ge s$ equals $\operatorname{rank}((\boldsymbol{A} - \lambda_{i}\boldsymbol{I}_{k})^{s-1}) - \operatorname{rank}((\boldsymbol{A} - \lambda_{i}\boldsymbol{I}_{k})^{s})$ (Horn and Johnson (2012, Lemma 3.1.18)).

**Note.** Section A.13 Matrix Decompositions. Source passage: Appendix_A/Appendix_A.md, lines 583-593; manuscript p. 967.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L590-L950)

---

### Definition (A.14 generalized eigenvalues and eigenvectors)

**Depends on:** Definition (A.8 determinant), Definition (A.9 characteristic equation eigenvalues and eigenvectors)

**Statement.**
Let $\boldsymbol{A}$ and $\boldsymbol{B}$ be $k \times k$ matrices. The generalized characteristic equation is

$$
\operatorname{det}(\mu \boldsymbol{B}-\boldsymbol{A})=0 .
$$

The solutions $\mu$ are known as **generalized eigenvalues** of $\boldsymbol{A}$ with respect to $\boldsymbol{B}$. Associated with each generalized eigenvalue $\mu$ is a **generalized eigenvector** $\boldsymbol{v}$ which satisfies

$$
\boldsymbol{A} \boldsymbol{v}=\boldsymbol{B} \boldsymbol{v} \mu .
$$

They are typically normalized so that $\boldsymbol{v}^{\prime} \boldsymbol{B} \boldsymbol{v}=1$ and thus $\mu=\boldsymbol{v}^{\prime} \boldsymbol{A} \boldsymbol{v}$.

A matrix expression is $\boldsymbol{A} \boldsymbol{V}=\boldsymbol{B} \boldsymbol{V} \boldsymbol{M}$ where $\boldsymbol{M}=\operatorname{diag}\left\{\mu_{1}, \ldots, \mu_{k}\right\}$.

**Note (addendum).** Mathematical completion: Three well-posedness conditions for the matrix pencil $(\boldsymbol{A}, \boldsymbol{B})$ on $\mathbb{R}^{k \times k}$ (Horn and Johnson (2012, Section 7.6)): (1) When $\boldsymbol{B}$ is singular, $\operatorname{det}(\mu\boldsymbol{B} - \boldsymbol{A})$ has degree $< k$ in $\mu$ and may have *no* finite roots (e.g., $k = 1, A = 1, B = 0$ gives $\operatorname{det}(\mu\cdot 0 - 1) = -1 \ne 0$) or vanish identically for all $\mu \in \mathbb{C}$ when $\ker(\boldsymbol{A}) \cap \ker(\boldsymbol{B}) \ne \{\boldsymbol{0}\}$; when $\boldsymbol{B}$ is nonsingular, $\operatorname{det}(\mu\boldsymbol{B} - \boldsymbol{A}) = \operatorname{det}(\boldsymbol{B})\operatorname{det}(\mu\boldsymbol{I}_{k} - \boldsymbol{B}^{-1}\boldsymbol{A})$ has exact degree $k$, and $\mu$ is a generalized eigenvalue iff $\ker(\mu\boldsymbol{B} - \boldsymbol{A}) \ne \{\boldsymbol{0}\}$ (requiring $\boldsymbol{v} \ne \boldsymbol{0}$). (2) Real normalization $\boldsymbol{v}^{\prime}\boldsymbol{Bv} = 1$ requires $\boldsymbol{v}^{\prime}\boldsymbol{Bv} > 0$, which is guaranteed for every $\boldsymbol{v} \in \mathbb{R}^{k} \setminus \{\boldsymbol{0}\}$ when $\boldsymbol{B} > 0$ (`Definition (A.10 positive semi-definite and positive definite matrices)`), whereas indefinite $\boldsymbol{B}$ can give $\boldsymbol{v}^{\prime}\boldsymbol{Bv} \le 0$. (3) Writing $\boldsymbol{AV} = \boldsymbol{BVM}$ with nonsingular $k \times k$ $\boldsymbol{V}$ requires $k$ linearly independent generalized eigenvectors, which is guaranteed when $\boldsymbol{A} = \boldsymbol{A}^{\prime}$ and $\boldsymbol{B} > 0$.

**Note.** Section A.14 Generalized Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 597-611; manuscript p. 967-968.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.14 properties of generalized eigenvalues and eigenvectors)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.13 matrix square root), Definition (A.14 generalized eigenvalues and eigenvectors), Theorem A.3

**Regime.** Deterministic; k x k matrices A and B (stated for real symmetric A, B and invertible B; see remark for B > 0).

**Delivers.** Reduction of generalized eigenproblems to standard eigenproblems of B^{-1/2} A B^{-1/2'} with B-orthonormal generalized eigenvectors V'BV = I_k, and shift property (B - A)v = Bv(1 - mu).

**Statement.**
If $\boldsymbol{A}$ and $\boldsymbol{B}$ are real and symmetric then the generalized eigenvalues are real.

Suppose in addition that $\boldsymbol{B}$ is invertible. Then the generalized eigenvalues of $\boldsymbol{A}$ with respect to $\boldsymbol{B}$ are equal to the eigenvalues of $\boldsymbol{B}^{-1 / 2} \boldsymbol{A} \boldsymbol{B}^{-1 / 2 \prime}$. The generalized eigenvectors $\boldsymbol{V}$ of $\boldsymbol{A}$ with respect to $\boldsymbol{B}$ are related to the eigenvectors $\boldsymbol{H}$ of $\boldsymbol{B}^{-1 / 2} \boldsymbol{A} \boldsymbol{B}^{-1 / 2 \prime}$ by the relationship $\boldsymbol{V}=\boldsymbol{B}^{-1 / 2 \prime} \boldsymbol{H}$. This implies $\boldsymbol{V}^{\prime} \boldsymbol{B} \boldsymbol{V}=\boldsymbol{I}_{k}$. Thus the generalized eigenvectors are orthogonalized with respect to the matrix $\boldsymbol{B}$.

If $\boldsymbol{A} \boldsymbol{v}=\boldsymbol{B} \boldsymbol{v} \mu$ then $(\boldsymbol{B}-\boldsymbol{A}) \boldsymbol{v}=\boldsymbol{B} \boldsymbol{v}(1-\mu)$. So a generalized eigenvalue of $\boldsymbol{B}-\boldsymbol{A}$ with respect to $\boldsymbol{B}$ is $1-\mu$ with associated eigenvector $\boldsymbol{v}$.

**Proof.** Not proved in source.

**Note (addendum).** The first two paragraphs state that generalized eigenvalues are real when $\boldsymbol{A}$ and $\boldsymbol{B}$ are real and symmetric, and express them via $\boldsymbol{B}^{-1/2}\boldsymbol{A}\boldsymbol{B}^{-1/2\prime}$ when $\boldsymbol{B}$ is invertible. Neither claim holds under symmetry and invertibility of $\boldsymbol{B}$ alone; the standard hypothesis is $\boldsymbol{B}>0$ (positive definiteness, as assumed in Section A.15): for $\boldsymbol{A}=\bigl[\begin{smallmatrix}0 & 1\\ 1 & 0\end{smallmatrix}\bigr]$ and $\boldsymbol{B}=\operatorname{diag}(1,-1)$, $\operatorname{det}(\mu\boldsymbol{B}-\boldsymbol{A})=-\mu^2-1=0$ has purely imaginary roots $\mu=\pm\mathrm{i}$, and a real matrix square root $\boldsymbol{B}^{1/2}$ is defined in Section A.13 only for $\boldsymbol{B}>0$.

**Note (addendum).** Mathematical completion (complete proof under $\boldsymbol{A} = \boldsymbol{A}^{\prime}$ and $\boldsymbol{B} > 0$): Under the standard definite-pencil hypothesis $\boldsymbol{A} = \boldsymbol{A}^{\prime} \in \mathbb{R}^{k \times k}$ and $\boldsymbol{B} > 0$ (needed in place of mere invertibility of symmetric $\boldsymbol{B}$; see addendum, Horn and Johnson (2012, Theorem 7.6.1), and Magnus and Neudecker (2019, Theorem 1.23)), let $\boldsymbol{B}^{1/2} \in \mathbb{R}^{k \times k}$ be any nonsingular matrix square root satisfying $\boldsymbol{B} = \boldsymbol{B}^{1/2}\boldsymbol{B}^{1/2\prime}$ (`Definition (A.13 matrix square root)`), set $\boldsymbol{B}^{-1/2} := (\boldsymbol{B}^{1/2})^{-1}$, and define $\boldsymbol{S} := \boldsymbol{B}^{-1/2}\boldsymbol{A}\boldsymbol{B}^{-1/2\prime} \in \mathbb{R}^{k \times k}$. *Proof*: Because $\boldsymbol{A} = \boldsymbol{A}^{\prime}$, $\boldsymbol{S}^{\prime} = \boldsymbol{B}^{-1/2}\boldsymbol{A}^{\prime}\boldsymbol{B}^{-1/2\prime} = \boldsymbol{S}$ is real symmetric. By items 3 and 4 of `Theorem A.1`, $\operatorname{det}(\mu\boldsymbol{B} - \boldsymbol{A}) = \operatorname{det}(\boldsymbol{B}^{1/2}(\mu\boldsymbol{I}_{k} - \boldsymbol{S})\boldsymbol{B}^{1/2\prime}) = \operatorname{det}(\boldsymbol{B})\operatorname{det}(\mu\boldsymbol{I}_{k} - \boldsymbol{S})$ with $\operatorname{det}(\boldsymbol{B}) > 0$ (`Theorem A.4` item 3 and `Theorem A.2` item 1), so the generalized eigenvalues of $\boldsymbol{A}$ with respect to $\boldsymbol{B}$ coincide (including multiplicities) with the eigenvalues of $\boldsymbol{S}$, which are all real by `Theorem A.3` (note that if $\boldsymbol{B} < 0$, negating $(\boldsymbol{A}, \boldsymbol{B}) \mapsto (-\boldsymbol{A}, -\boldsymbol{B})$ still gives real generalized eigenvalues). Spectrally decomposing $\boldsymbol{S} = \boldsymbol{HMH}^{\prime}$ with $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{k}$ and $\boldsymbol{M} = \operatorname{diag}(\mu_{1}, \dots, \mu_{k})$ (`Theorem A.3`) and setting $\boldsymbol{V} := \boldsymbol{B}^{-1/2\prime}\boldsymbol{H}$ (nonsingular), we obtain $\boldsymbol{V}^{\prime}\boldsymbol{BV} = \boldsymbol{H}^{\prime}\boldsymbol{B}^{-1/2}(\boldsymbol{B}^{1/2}\boldsymbol{B}^{1/2\prime})\boldsymbol{B}^{-1/2\prime}\boldsymbol{H} = \boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{k}$ and $\boldsymbol{AV} = \boldsymbol{B}^{1/2}\boldsymbol{SH} = \boldsymbol{B}^{1/2}\boldsymbol{HM} = (\boldsymbol{B}^{1/2}\boldsymbol{B}^{1/2\prime})(\boldsymbol{B}^{-1/2\prime}\boldsymbol{H})\boldsymbol{M} = \boldsymbol{BVM}$. Finally, for arbitrary $\boldsymbol{A}, \boldsymbol{B} \in \mathbb{C}^{k \times k}$, $\boldsymbol{Av} = \boldsymbol{Bv}\mu$ ($\boldsymbol{v} \ne \boldsymbol{0}$) subtracts directly from $\boldsymbol{Bv} = \boldsymbol{Bv}\cdot 1$ to give $(\boldsymbol{B} - \boldsymbol{A})\boldsymbol{v} = \boldsymbol{Bv}(1 - \mu)$.

**Note.** Section A.14 Generalized Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 613-617; manuscript p. 968.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L961-L1109). Also: [`result_A_14_properties_generalized_eigenvalues_eigenvectors_shift`](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1111-L1117)

---

### Theorem A.5

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.8 determinant), Definition (A.14 generalized eigenvalues and eigenvectors), Theorem A.1

**Regime.** Deterministic; invertible p x p matrix B, invertible r x r matrix C, and p x r matrix A.

**Delivers.** Equality of non-zero generalized eigenvalues of (A.8) and (A.9) and the eigenvector transformation w = mu^{-1/2} C^{-1} A' v in (A.10).

**Statement.**
**Theorem A.5** Suppose that $\boldsymbol{B}$ and $\boldsymbol{C}$ are invertible $p \times p$ and $r \times r$ matrices, respectively, and $\boldsymbol{A}$ is $p \times r$. Then the generalized eigenvalue problems

$$
\operatorname{det}\left(\mu \boldsymbol{B}-\boldsymbol{A} \boldsymbol{C}^{-1} \boldsymbol{A}^{\prime}\right)=0 \tag{A.8}
$$

and

$$
\operatorname{det}\left(\mu \boldsymbol{C}-\boldsymbol{A}^{\prime} \boldsymbol{B}^{-1} \boldsymbol{A}\right)=0 \tag{A.9}
$$

have the same non-zero generalized eigenvalues. Furthermore, for any such generalized eigenvalue $\mu$, if $\boldsymbol{v}$ and $\boldsymbol{w}$ are the associated generalized eigenvectors of (A.8) and (A.9), then

$$
\boldsymbol{w}=\mu^{-1 / 2} \boldsymbol{C}^{-1} \boldsymbol{A}^{\prime} \boldsymbol{v} . \tag{A.10}
$$

**Proof.**
Let $\mu \neq 0$ be an eigenvalue of (A.8). Using Theorem A.1.8

$$
\begin{aligned}
0 & =\operatorname{det}\left(\mu \boldsymbol{B}-\boldsymbol{A} \boldsymbol{C}^{-1} \boldsymbol{A}^{\prime}\right) \\
& =\frac{\operatorname{det}(\mu \boldsymbol{B})}{\operatorname{det}(\boldsymbol{C})} \operatorname{det}\left(\boldsymbol{C}-\boldsymbol{A}^{\prime}(\mu \boldsymbol{B})^{-1} \boldsymbol{A}\right) \\
& =\frac{\operatorname{det}(\boldsymbol{B})}{\operatorname{det}(\boldsymbol{C})} \operatorname{det}\left(\mu \boldsymbol{C}-\boldsymbol{A}^{\prime} \boldsymbol{B}^{-1} \boldsymbol{A}\right) .
\end{aligned}
$$

Since $\operatorname{det}(\boldsymbol{B}) / \operatorname{det}(\boldsymbol{C}) \neq 0$ this implies (A.10) holds. Hence $\mu$ is an eigenvalue of (A.9), as claimed.
We next show that (A.10) is an eigenvector of (A.9). Note that the solutions to (A.8) and (A.9) satisfy

$$
\boldsymbol{B} \boldsymbol{v} \mu=\boldsymbol{A} \boldsymbol{C}^{-1} \boldsymbol{A}^{\prime} \boldsymbol{v} \tag{A.11}
$$

and

$$
\boldsymbol{C} \boldsymbol{w} \mu=\boldsymbol{A}^{\prime} \boldsymbol{B}^{-1} \boldsymbol{A} \boldsymbol{w} \tag{A.12}
$$

and are normalized so that $\boldsymbol{v}^{\prime} \boldsymbol{B} \boldsymbol{v}=1$ and $\boldsymbol{w}^{\prime} \boldsymbol{C} \boldsymbol{w}=1$. We show that (A.10) satisfies (A.12). Using (A.10), we find that the left-side of (A.12) equals

$$
\boldsymbol{C}\left(\mu^{-1 / 2} \boldsymbol{C}^{-1} \boldsymbol{A}^{\prime}\right) \mu=\boldsymbol{A}^{\prime} \mu^{1 / 2}=\boldsymbol{A}^{\prime} \boldsymbol{B}^{-1} \boldsymbol{B} \boldsymbol{v} \mu^{1 / 2}=\boldsymbol{A}^{\prime} \boldsymbol{B}^{-1} \boldsymbol{A} \boldsymbol{C}^{-1} \boldsymbol{A}^{\prime} \boldsymbol{v} \mu^{-1 / 2}=\boldsymbol{A}^{\prime} \boldsymbol{B}^{-1} \boldsymbol{A} \boldsymbol{w} .
$$

The third equality is (A.11) and the final is (A.10). This shows that (A.12) holds and thus (A.10) is an eigenvector of (A.9) as stated.

**Note (printed slip).** In the proof, the third line of the determinant display omits the scalar factor $\mu^{p-r}$ when $p\neq r$ (since $\operatorname{det}(\mu\boldsymbol{B})=\mu^{p}\operatorname{det}(\boldsymbol{B})$ whereas factoring $\mu^{-1}$ from the $r\times r$ matrix extracts $\mu^{-r}$), though $\mu\neq 0$ leaves the conclusion unaffected.

**Note (printed slip).** In the proof, the sentence following the determinant display prints 'this implies (A.10) holds'; read '(A.9) holds'.

**Note (printed slip).** In the proof, the final display prints $\boldsymbol{C}(\mu^{-1/2}\boldsymbol{C}^{-1}\boldsymbol{A}^{\prime})\mu = \boldsymbol{A}^{\prime}\mu^{1/2}$ in its first two expressions, omitting the eigenvector $\boldsymbol{v}$; read $\boldsymbol{C}(\mu^{-1/2}\boldsymbol{C}^{-1}\boldsymbol{A}^{\prime}\boldsymbol{v})\mu = \boldsymbol{A}^{\prime}\boldsymbol{v}\mu^{1/2}$.

**Note (addendum).** Mathematical completion (audit of proof, non-vanishing of $\boldsymbol{w}$, and symmetry/positivity hypotheses for normalization): Compare Johansen (1995, Lemma A.9). (1) *Spectrum and multiplicities*: For arbitrary nonsingular $\boldsymbol{B} \in \mathbb{R}^{p \times p}$, nonsingular $\boldsymbol{C} \in \mathbb{R}^{r \times r}$, and $\boldsymbol{A} \in \mathbb{R}^{p \times r}$, the corrected determinant identity (see printed-slip note) via items 2 and 8 of `Theorem A.1` for $\mu \ne 0$ is $\operatorname{det}(\mu\boldsymbol{B} - \boldsymbol{AC}^{-1}\boldsymbol{A}^{\prime}) = \frac{\operatorname{det}(\mu\boldsymbol{B})}{\operatorname{det}(\boldsymbol{C})}\operatorname{det}(\boldsymbol{C} - \boldsymbol{A}^{\prime}(\mu\boldsymbol{B})^{-1}\boldsymbol{A}) = \mu^{p-r}\frac{\operatorname{det}(\boldsymbol{B})}{\operatorname{det}(\boldsymbol{C})}\operatorname{det}(\mu\boldsymbol{C} - \boldsymbol{A}^{\prime}\boldsymbol{B}^{-1}\boldsymbol{A})$, proving that (A.8) and (A.9) share the exact same non-zero generalized eigenvalues $\mu \in \mathbb{C} \setminus \{0\}$ with identical algebraic multiplicities. (2) *Non-zero eigenvector check*: To conclude that $\boldsymbol{w} := \mu^{-1/2}\boldsymbol{C}^{-1}\boldsymbol{A}^{\prime}\boldsymbol{v}$ in (A.10) is a genuine generalized eigenvector of (A.9), one must also verify $\boldsymbol{w} \ne \boldsymbol{0}$ (omitted in the printed proof): from (A.11), $\boldsymbol{Bv}\mu = \boldsymbol{AC}^{-1}\boldsymbol{A}^{\prime}\boldsymbol{v} = \mu^{1/2}\boldsymbol{Aw}$; if $\boldsymbol{w} = \boldsymbol{0}$, then $\mu \ne 0$ and invertibility of $\boldsymbol{B}$ force $\boldsymbol{v} = \boldsymbol{0}$, contradicting $\boldsymbol{v} \ne \boldsymbol{0}$! (3) *Real $\mu^{-1/2}$ and normalization $\boldsymbol{w}^{\prime}\boldsymbol{Cw} = 1$*: Under mere invertibility of $\boldsymbol{B}$ and $\boldsymbol{C}$, a non-zero root $\mu$ can be negative or complex so $\mu^{-1/2} \notin \mathbb{R}$ (e.g., $p = r = 1, A = 1, B = 1, C = -1$ gives $\mu = -1$), and $\boldsymbol{w}^{\prime}\boldsymbol{Cw}$ need not equal $1$ when $\boldsymbol{C} \ne \boldsymbol{C}^{\prime}$. Under Johansen's canonical-correlation hypotheses $\boldsymbol{B} > 0$ and $\boldsymbol{C} > 0$ (hence $\boldsymbol{B} = \boldsymbol{B}^{\prime}, \boldsymbol{C} = \boldsymbol{C}^{\prime}$, $\boldsymbol{C}^{-1} > 0$, and $\boldsymbol{AC}^{-1}\boldsymbol{A}^{\prime} \ge 0$ by `Theorem A.4`), every non-zero generalized eigenvalue satisfies $\mu = (\boldsymbol{v}^{\prime}\boldsymbol{AC}^{-1}\boldsymbol{A}^{\prime}\boldsymbol{v})/(\boldsymbol{v}^{\prime}\boldsymbol{Bv}) > 0$ so $\mu^{-1/2} \in (0, \infty)$ is real, and if $\boldsymbol{v}^{\prime}\boldsymbol{Bv} = 1$, then symmetry $(\boldsymbol{C}^{-1})^{\prime} = \boldsymbol{C}^{-1}$ and (A.11) yield $\boldsymbol{w}^{\prime}\boldsymbol{Cw} = \mu^{-1}\boldsymbol{v}^{\prime}\boldsymbol{A}(\boldsymbol{C}^{-1})^{\prime}\boldsymbol{CC}^{-1}\boldsymbol{A}^{\prime}\boldsymbol{v} = \mu^{-1}\boldsymbol{v}^{\prime}\boldsymbol{AC}^{-1}\boldsymbol{A}^{\prime}\boldsymbol{v} = \mu^{-1}\boldsymbol{v}^{\prime}(\boldsymbol{Bv}\mu) = \boldsymbol{v}^{\prime}\boldsymbol{Bv} = 1$ (defining a bijection onto $\boldsymbol{C}$-normalized eigenvectors of (A.9) with inverse $\boldsymbol{v} = \mu^{-1/2}\boldsymbol{B}^{-1}\boldsymbol{Aw}$).

**Note.** The sentence preceding the theorem attributes this dual generalized eigenvalue result to Lemma A.9 of Johansen (1995). Section A.14 Generalized Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 621-637; proof lines 639-668; manuscript p. 968.

**Note (references).** (1) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1160-L1390). Also: [`theorem_A_5_roundtrip`](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1392-L1416), [`theorem_A_5_eigvec_isUnit`](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1418-L1451)

---

### Result (A.15 quadratic form and trace extrema)

**Depends on:** Definition (A.5 trace), Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Definition (A.9 characteristic equation eigenvalues and eigenvectors), Theorem A.3

**Regime.** Deterministic; k x k real symmetric matrix A with ordered eigenvalues lambda_1 >= ... >= lambda_k and orthonormal eigenvectors h_1, ..., h_k.

**Delivers.** Rayleigh-quotient extrema lambda_1 and lambda_k of x'Ax/x'x and multivariate trace extrema sum_{i=1}^ell lambda_i and sum_{i=1}^ell lambda_{k-i+1} with their eigenvector solutions.

**Statement.**
Let $\boldsymbol{A}$ denote a $k \times k$ real symmetric matrix. Let $\lambda_{1} \geq \cdots \geq \lambda_{k}$ be the ordered eigenvalues of $\boldsymbol{A}$ and $\boldsymbol{h}_{1}, \ldots, \boldsymbol{h}_{k}$ the associated ordered eigenvectors.

We start with results for the extrema of $\boldsymbol{x}^{\prime} \boldsymbol{A} \boldsymbol{x}$. Throughout this Section when we refer to the "solution" of an extremum problem it is the solution to the normalized expression.

- $\max _{\boldsymbol{x}^{\prime} \boldsymbol{x}=1} \boldsymbol{x}^{\prime} \boldsymbol{A} \boldsymbol{x}=\max _{\boldsymbol{x}} \frac{\boldsymbol{x}^{\prime} \boldsymbol{A} \boldsymbol{x}}{\boldsymbol{x}^{\prime} \boldsymbol{x}}=\lambda_{1}$. The solution is $\boldsymbol{x}=\boldsymbol{h}_{1}$. (That is, the maximizer of $\boldsymbol{x}^{\prime} \boldsymbol{A} \boldsymbol{x}$ over $\boldsymbol{x}^{\prime} \boldsymbol{x}=1$.)
- $\min _{\boldsymbol{x}^{\prime} \boldsymbol{x}=1} \boldsymbol{x}^{\prime} \boldsymbol{A x}=\min _{\boldsymbol{x}} \frac{\boldsymbol{x}^{\prime} \boldsymbol{A x}}{\boldsymbol{x}^{\prime} \boldsymbol{x}}=\lambda_{k}$. The solution is $\boldsymbol{x}=\boldsymbol{h}_{k}$.

Multivariate generalizations can involve either the trace or the determinant.

- $\max _{\boldsymbol{X}^{\prime} \boldsymbol{X}=\boldsymbol{I}_{\ell}} \operatorname{tr}\left(\boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)=\max _{\boldsymbol{X}} \operatorname{tr}\left(\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)=\sum_{i=1}^{\ell} \lambda_{i}$.
  The solution is $\boldsymbol{X}=\left[\boldsymbol{h}_{1}, \ldots, \boldsymbol{h}_{\ell}\right]$.
- $\min _{\boldsymbol{X}^{\prime} \boldsymbol{X}=\boldsymbol{I}_{\ell}} \operatorname{tr}\left(\boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)=\min _{\boldsymbol{X}} \operatorname{tr}\left(\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)=\sum_{i=1}^{\ell} \lambda_{k-i+1}$.
  The solution is $\boldsymbol{X}=\left[\boldsymbol{h}_{k-\ell+1}, \ldots, \boldsymbol{h}_{k}\right]$.

**Proof.** Not proved in source. The book says: "For a proof see Theorem 11.13 of Magnus and Neudecker (2019)."

**Note (addendum).** Mathematical completion (domain restrictions and self-contained proof of Rayleigh–Ritz and Ky Fan trace extrema): Assume $1 \le \ell \le k$ and $\boldsymbol{A} = \boldsymbol{A}^{\prime} \in \mathbb{R}^{k \times k}$ with $\boldsymbol{A} = \boldsymbol{H\Lambda H}^{\prime}$, $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{k}$, and $\lambda_{1} \ge \dots \ge \lambda_{k}$ (`Theorem A.3`; Horn and Johnson (2012, Theorem 4.2.2) and Magnus and Neudecker (2019, Theorem 11.13)). In the unconstrained quotients, $\boldsymbol{x}$ must range over $\mathbb{R}^{k} \setminus \{\boldsymbol{0}\}$ ($\boldsymbol{x}^{\prime}\boldsymbol{x} > 0$) and $\boldsymbol{X} \in \mathbb{R}^{k \times \ell}$ must range over matrices of full column rank $\ell$ (so $\boldsymbol{X}^{\prime}\boldsymbol{X} > 0$ is invertible by `Theorem A.4` item 1); note also that 'the solution' is unique only up to orthogonal transformations ($\pm\boldsymbol{h}_{1}$, or $\boldsymbol{X} = [\boldsymbol{h}_{1}, \dots, \boldsymbol{h}_{\ell}]\boldsymbol{Q}$ for any $\boldsymbol{Q}^{\prime}\boldsymbol{Q} = \boldsymbol{I}_{\ell}$, when $\lambda_{\ell} > \lambda_{\ell+1}$; in general the maximizers are exactly the $\boldsymbol{X}$ with $\boldsymbol{X}^{\prime}\boldsymbol{X} = \boldsymbol{I}_{\ell}$ whose column space contains every eigenvector with eigenvalue $> \lambda_{\ell}$ and lies in the span of the eigenvectors with eigenvalue $\ge \lambda_{\ell}$, so for $\boldsymbol{A} = \operatorname{diag}(3, 1, 1, 0)$ and $\ell = 2$ the frame $[\boldsymbol{e}_{1}, \boldsymbol{e}_{3}]$ is optimal but $[\boldsymbol{e}_{2}, \boldsymbol{e}_{3}]$ is not). *Proof*: (1) *Normalization equivalence*: For $\boldsymbol{x} \ne \boldsymbol{0}$, $\tilde{\boldsymbol{x}} := \boldsymbol{x}/\|\boldsymbol{x}\|$ satisfies $\tilde{\boldsymbol{x}}^{\prime}\tilde{\boldsymbol{x}} = 1$ and $\frac{\boldsymbol{x}^{\prime}\boldsymbol{Ax}}{\boldsymbol{x}^{\prime}\boldsymbol{x}} = \tilde{\boldsymbol{x}}^{\prime}\boldsymbol{A}\tilde{\boldsymbol{x}}$; for full-column-rank $\boldsymbol{X} \in \mathbb{R}^{k \times \ell}$, setting $\boldsymbol{G} := (\boldsymbol{X}^{\prime}\boldsymbol{X})^{1/2} > 0$ (`Definition (A.13 matrix square root)`) and $\tilde{\boldsymbol{X}} := \boldsymbol{XG}^{-1}$ gives $\tilde{\boldsymbol{X}}^{\prime}\tilde{\boldsymbol{X}} = \boldsymbol{I}_{\ell}$ and, by `Result (A.5 trace of a matrix product)`, $\operatorname{tr}((\boldsymbol{X}^{\prime}\boldsymbol{X})^{-1}\boldsymbol{X}^{\prime}\boldsymbol{AX}) = \operatorname{tr}(\boldsymbol{G}^{-2}\boldsymbol{X}^{\prime}\boldsymbol{AX}) = \operatorname{tr}(\tilde{\boldsymbol{X}}^{\prime}\boldsymbol{A}\tilde{\boldsymbol{X}})$. (2) *Vector Rayleigh–Ritz ($\ell = 1$)*: For $\boldsymbol{x}^{\prime}\boldsymbol{x} = 1$, $\boldsymbol{y} := \boldsymbol{H}^{\prime}\boldsymbol{x}$ satisfies $\sum_{i=1}^{k} y_{i}^{2} = 1$ and $\boldsymbol{x}^{\prime}\boldsymbol{Ax} = \sum_{i=1}^{k} \lambda_{i}y_{i}^{2} \in [\lambda_{k}\sum_{i=1}^{k} y_{i}^{2}, \lambda_{1}\sum_{i=1}^{k} y_{i}^{2}] = [\lambda_{k}, \lambda_{1}]$, attained at $\boldsymbol{x} = \boldsymbol{h}_{k}$ and $\boldsymbol{x} = \boldsymbol{h}_{1}$. (3) *Multivariate trace extrema*: Given $\boldsymbol{X}^{\prime}\boldsymbol{X} = \boldsymbol{I}_{\ell}$, set $\boldsymbol{Y} := \boldsymbol{H}^{\prime}\boldsymbol{X} \in \mathbb{R}^{k \times \ell}$ ($\boldsymbol{Y}^{\prime}\boldsymbol{Y} = \boldsymbol{I}_{\ell}$) and extend $\boldsymbol{Y}$ via Gram–Schmidt to an orthogonal matrix $[\boldsymbol{Y}\;\boldsymbol{Z}] \in \mathbb{R}^{k \times k}$, so $\boldsymbol{YY}^{\prime} + \boldsymbol{ZZ}^{\prime} = \boldsymbol{I}_{k}$. The diagonal weights $w_{i} := (\boldsymbol{YY}^{\prime})_{ii} = \sum_{j=1}^{\ell} Y_{ij}^{2}$ satisfy $0 \le w_{i} = 1 - (\boldsymbol{ZZ}^{\prime})_{ii} \le 1$ ($1 \le i \le k$) and $\sum_{i=1}^{k} w_{i} = \operatorname{tr}(\boldsymbol{YY}^{\prime}) = \operatorname{tr}(\boldsymbol{Y}^{\prime}\boldsymbol{Y}) = \ell$, while $\operatorname{tr}(\boldsymbol{X}^{\prime}\boldsymbol{AX}) = \operatorname{tr}(\boldsymbol{\Lambda YY}^{\prime}) = \sum_{i=1}^{k} \lambda_{i}w_{i}$. Since $\lambda_{i} \ge \lambda_{\ell}$ with $1 - w_{i} \ge 0$ for $i \le \ell$ and $\lambda_{i} \le \lambda_{\ell}$ with $w_{i} \ge 0$ for $i > \ell$, we obtain $\sum_{i=1}^{\ell} \lambda_{i} - \sum_{i=1}^{k} \lambda_{i}w_{i} = \sum_{i=1}^{\ell} \lambda_{i}(1 - w_{i}) - \sum_{i=\ell+1}^{k} \lambda_{i}w_{i} \ge \lambda_{\ell}(\sum_{i=1}^{\ell}(1 - w_{i}) - \sum_{i=\ell+1}^{k} w_{i}) = \lambda_{\ell}(\ell - \ell) = 0$, attained at $\boldsymbol{X} = [\boldsymbol{h}_{1}, \dots, \boldsymbol{h}_{\ell}]$ ($w_{1} = \dots = w_{\ell} = 1$); applying this maximum to $-\boldsymbol{A}$ (eigenvalues $-\lambda_{k} \ge \dots \ge -\lambda_{1}$) yields $\min_{\boldsymbol{X}^{\prime}\boldsymbol{X}=\boldsymbol{I}_{\ell}}\operatorname{tr}(\boldsymbol{X}^{\prime}\boldsymbol{AX}) = \sum_{i=1}^{\ell} \lambda_{k-i+1}$ at $\boldsymbol{X} = [\boldsymbol{h}_{k-\ell+1}, \dots, \boldsymbol{h}_{k}]$.

**Note.** Section A.15 Extrema of Quadratic Forms. Source passage: Appendix_A/Appendix_A.md, lines 674-686; manuscript p. 969.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L2415-L2627)

---

### Result (A.15 determinant extrema of quadratic forms)

**Depends on:** Definition (A.8 determinant), Definition (A.10 positive semi-definite and positive definite matrices), Theorem A.3, Theorem A.4

**Regime.** Deterministic; k x k real symmetric positive definite matrix A > 0 with ordered eigenvalues lambda_1 >= ... >= lambda_k and orthonormal eigenvectors h_1, ..., h_k.

**Delivers.** Multivariate determinant-ratio extrema of det(X'AX)/det(X'X) and det(X'(I - A)X)/det(X'X) in terms of products of ordered eigenvalues.

**Statement.**
Suppose as well that $\boldsymbol{A}>0$ with ordered eigenvalues $\lambda_{1} \geq \lambda_{2} \geq \cdots \geq \lambda_{k}$ and eigenvectors $\left[\boldsymbol{h}_{1}, \ldots, \boldsymbol{h}_{k}\right]$.

- $\max _{\boldsymbol{X}^{\prime} \boldsymbol{X}=\boldsymbol{I}_{\ell}} \operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)=\max _{\boldsymbol{X}} \frac{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)}{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)}=\prod_{i=1}^{\ell} \lambda_{i}$. The solution is $\boldsymbol{X}=\left[\boldsymbol{h}_{1}, \ldots, \boldsymbol{h}_{\ell}\right]$.
- $\min _{\boldsymbol{X}^{\prime} \boldsymbol{X}=\boldsymbol{I}_{\ell}} \operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)=\min _{\boldsymbol{X}} \frac{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)}{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)}=\prod_{i=1}^{\ell} \lambda_{k-i+1}$. The solution is $\boldsymbol{X}=\left[\boldsymbol{h}_{k-\ell+1}, \ldots, \boldsymbol{h}_{k}\right]$.
- $\max _{\boldsymbol{X}^{\prime} \boldsymbol{X}=\boldsymbol{I}_{\ell}} \operatorname{det}\left(\boldsymbol{X}^{\prime}(\boldsymbol{I}-\boldsymbol{A}) \boldsymbol{X}\right)=\max _{\boldsymbol{X}} \frac{\operatorname{det}\left(\boldsymbol{X}^{\prime}(\boldsymbol{I}-\boldsymbol{A}) \boldsymbol{X}\right)}{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)}=\prod_{i=1}^{\ell}\left(1-\lambda_{k-i+1}\right)$. The solution is $\boldsymbol{X}=\left[\boldsymbol{h}_{k-\ell+1}, \ldots, \boldsymbol{h}_{k}\right]$.
- $\min _{\boldsymbol{X}^{\prime} \boldsymbol{X}=\boldsymbol{I}_{\ell}} \operatorname{det}\left(\boldsymbol{X}^{\prime}(\boldsymbol{I}-\boldsymbol{A}) \boldsymbol{X}\right)=\min _{\boldsymbol{X}} \frac{\operatorname{det}\left(\boldsymbol{X}^{\prime}(\boldsymbol{I}-\boldsymbol{A}) \boldsymbol{X}\right)}{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)}=\prod_{i=1}^{\ell}\left(1-\lambda_{i}\right)$. The solution is $\boldsymbol{X}=\left[\boldsymbol{h}_{1}, \ldots, \boldsymbol{h}_{\ell}\right]$.

**Proof.** Not proved in source. The book says: "For a proof see Theorem 11.15 of Magnus and Neudecker (2019)."

**Note (addendum).** The last two bullet items maximize and minimize $\operatorname{det}(\boldsymbol{X}^{\prime}(\boldsymbol{I}-\boldsymbol{A})\boldsymbol{X})$ under the stated hypothesis $\boldsymbol{A}>0$ alone. When $\ell\geq 2$, those product formulas also require $\boldsymbol{I}-\boldsymbol{A}>0$ (so every $1-\lambda_i>0$, as in Magnus and Neudecker, 2019, Theorem 11.15), since two negative factors $1-\lambda_i<0$ can otherwise multiply to a positive determinant exceeding the printed maximum.

**Note (addendum).** Mathematical completion (exact rank/PSD hypotheses and self-contained proof via Poincaré interlacing): Assume $1 \le \ell \le k$, $\operatorname{rank}(\boldsymbol{X}) = \ell$ in the unconstrained ratios (so $\operatorname{det}(\boldsymbol{X}^{\prime}\boldsymbol{X}) > 0$), $\boldsymbol{A} \ge 0$ in the first and second bullets (constrained and ratio forms alike; $\boldsymbol{A} > 0$ is a special case), and in the third and fourth bullets assume instead (no sign condition on $\boldsymbol{A}$ is needed there) $\boldsymbol{I}_{k} - \boldsymbol{A} \ge 0$ ($\lambda_{1} \le 1$) whenever $\ell \ge 2$ (see addendum; explicit counterexample breaking both formulas when $\lambda_{1} > 1$: for $k = 3, \ell = 2$, and $\boldsymbol{A} = \operatorname{diag}(4, 3, 1/2) > 0$, $\boldsymbol{X} = [\boldsymbol{h}_{1}, \boldsymbol{h}_{2}]$ gives $\operatorname{det}(\boldsymbol{X}^{\prime}(\boldsymbol{I}_{3} - \boldsymbol{A})\boldsymbol{X}) = (-3)(-2) = 6 > -1 = (1 - \lambda_{3})(1 - \lambda_{2})$, while $\boldsymbol{X} = [\boldsymbol{h}_{1}, \boldsymbol{h}_{3}]$ gives $-3/2 < 6 = (1 - \lambda_{1})(1 - \lambda_{2})$; Magnus and Neudecker (2019, Theorem 11.15)). *Proof*: (1) For any $\boldsymbol{X} \in \mathbb{R}^{k \times \ell}$ of rank $\ell$, setting $\boldsymbol{G} := (\boldsymbol{X}^{\prime}\boldsymbol{X})^{1/2} > 0$ and $\tilde{\boldsymbol{X}} := \boldsymbol{XG}^{-1}$ ($\tilde{\boldsymbol{X}}^{\prime}\tilde{\boldsymbol{X}} = \boldsymbol{I}_{\ell}$) gives $\operatorname{det}(\tilde{\boldsymbol{X}}^{\prime}\boldsymbol{M}\tilde{\boldsymbol{X}}) = \operatorname{det}(\boldsymbol{X}^{\prime}\boldsymbol{MX})/\operatorname{det}(\boldsymbol{X}^{\prime}\boldsymbol{X})$ by items 3 and 4 of `Theorem A.1`. (2) *Poincaré separation* (Magnus and Neudecker (2019, Theorem 11.10); Horn and Johnson (2012, Theorem 4.3.28)): Let $\boldsymbol{X}^{\prime}\boldsymbol{X} = \boldsymbol{I}_{\ell}$ and let $\nu_{1} \ge \dots \ge \nu_{\ell}$ be the ordered eigenvalues of $\boldsymbol{X}^{\prime}\boldsymbol{AX}$ with orthonormal eigenvectors $\boldsymbol{u}_{1}, \dots, \boldsymbol{u}_{\ell} \in \mathbb{R}^{\ell}$. Fix $j \in \{1, \dots, \ell\}$: since $\boldsymbol{X}$ is injective ($\boldsymbol{X}^{\prime}\boldsymbol{X} = \boldsymbol{I}_{\ell}$), $U_{j} := \operatorname{span}\{\boldsymbol{Xu}_{1}, \dots, \boldsymbol{Xu}_{j}\} \subseteq \mathbb{R}^{k}$ has dimension $j$ while $W_{j} := \operatorname{span}\{\boldsymbol{h}_{j}, \dots, \boldsymbol{h}_{k}\}$ has dimension $k - j + 1$; because $j + (k - j + 1) = k + 1 > k$, $U_{j} \cap W_{j}$ contains a unit vector $\boldsymbol{x} = \boldsymbol{Xz}$ ($\|\boldsymbol{z}\| = 1, \boldsymbol{z} \in \operatorname{span}\{\boldsymbol{u}_{1}, \dots, \boldsymbol{u}_{j}\}$), yielding $\nu_{j} \le \boldsymbol{z}^{\prime}(\boldsymbol{X}^{\prime}\boldsymbol{AX})\boldsymbol{z} = \boldsymbol{x}^{\prime}\boldsymbol{Ax} \le \lambda_{j}$, and applying this upper bound to $-\boldsymbol{A}$ at index $\ell - j + 1$ gives $\lambda_{k-\ell+j} \le \nu_{j} \le \lambda_{j}$ for every $j = 1, \dots, \ell$. (3) Since $\boldsymbol{A} \ge 0$ implies $0 \le \lambda_{k-\ell+j} \le \nu_{j} \le \lambda_{j}$, multiplying these $\ell$ non-negative inequalities and invoking item 1 of `Theorem A.2` ($\operatorname{det}(\boldsymbol{X}^{\prime}\boldsymbol{AX}) = \prod_{j=1}^{\ell} \nu_{j}$) gives $\prod_{j=1}^{\ell} \lambda_{k-\ell+j} \le \operatorname{det}(\boldsymbol{X}^{\prime}\boldsymbol{AX}) \le \prod_{j=1}^{\ell} \lambda_{j}$, attained at $[\boldsymbol{h}_{k-\ell+1}, \dots, \boldsymbol{h}_{k}]$ and $[\boldsymbol{h}_{1}, \dots, \boldsymbol{h}_{\ell}]$; when $\boldsymbol{I}_{k} - \boldsymbol{A} \ge 0$ (or $\ell = 1$), $\boldsymbol{I}_{k} - \boldsymbol{A}$ has ordered eigenvalues $1 - \lambda_{k} \ge \dots \ge 1 - \lambda_{1} \ge 0$ (`Theorem A.2` item 6) with reversed eigenvectors $[\boldsymbol{h}_{k}, \dots, \boldsymbol{h}_{1}]$, so the same argument yields bullets 3 and 4.

**Note.** Section A.15 Extrema of Quadratic Forms. Source passage: Appendix_A/Appendix_A.md, lines 690-695; manuscript p. 969.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L2629-L2818)

---

### Result (A.15 generalized extrema of quadratic forms)

**Depends on:** Definition (A.5 trace), Definition (A.8 determinant), Definition (A.10 positive semi-definite and positive definite matrices), Definition (A.14 generalized eigenvalues and eigenvectors), Result (A.14 properties of generalized eigenvalues and eigenvectors), Result (A.15 quadratic form and trace extrema), Result (A.15 determinant extrema of quadratic forms)

**Regime.** Deterministic; k x k real symmetric matrices A and B with B > 0 (and A > 0 for the determinant extrema), ordered generalized eigenvalues mu_1 >= ... >= mu_k, and B-orthonormal generalized eigenvectors v_1, ..., v_k.

**Delivers.** Generalized Rayleigh-quotient, trace, and determinant-ratio extrema in terms of generalized eigenvalues mu_i and generalized eigenvectors v_i.

**Statement.**
Let $\boldsymbol{A}$ and $\boldsymbol{B}$ be $k \times k$ real symmetric matrices with $\boldsymbol{B}>0$. Let $\mu_{1} \geq \cdots \geq \mu_{k}$ be the ordered generalized eigenvalues of $\boldsymbol{A}$ with respect to $\boldsymbol{B}$ and $\boldsymbol{v}_{1}, \ldots, \boldsymbol{v}_{k}$ the associated ordered eigenvectors.

- $\max _{\boldsymbol{x}^{\prime} \boldsymbol{B} \boldsymbol{x}=1} \boldsymbol{x}^{\prime} \boldsymbol{A x}=\max _{\boldsymbol{x}} \frac{\boldsymbol{x}^{\prime} \boldsymbol{A x}}{\boldsymbol{x}^{\prime} \boldsymbol{x}}=\mu_{1}$. The solution is $\boldsymbol{x}=\boldsymbol{v}_{1}$.
- $\min _{\boldsymbol{x}^{\prime} \boldsymbol{B} \boldsymbol{x}=1} \boldsymbol{x}^{\prime} \boldsymbol{A x}=\min _{\boldsymbol{x}} \frac{\boldsymbol{x}^{\prime} \boldsymbol{A x}}{\boldsymbol{x}^{\prime} \boldsymbol{x}}=\mu_{k}$. The solution is $\boldsymbol{x}=\boldsymbol{v}_{k}$.

- $\max _{\boldsymbol{X}^{\prime} \boldsymbol{B} \boldsymbol{X}=\boldsymbol{I}_{\ell}} \operatorname{tr}\left(\boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)=\max _{\boldsymbol{X}} \operatorname{tr}\left(\left(\boldsymbol{X}^{\prime} \boldsymbol{B} \boldsymbol{X}\right)^{-1} \boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)=\sum_{i=1}^{\ell} \mu_{i}$.
  The solution is $\boldsymbol{X}=\left[\boldsymbol{v}_{1}, \ldots, \boldsymbol{v}_{\ell}\right]$.
- $\min _{\boldsymbol{X}^{\prime} \boldsymbol{B} \boldsymbol{X}=\boldsymbol{I}_{\ell}} \operatorname{tr}\left(\boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)=\min _{\boldsymbol{X}} \operatorname{tr}\left(\left(\boldsymbol{X}^{\prime} \boldsymbol{B} \boldsymbol{X}\right)^{-1} \boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)=\sum_{i=1}^{\ell} \mu_{k-i+1}$.
  The solution is $\boldsymbol{X}=\left[\boldsymbol{v}_{k-\ell+1}, \ldots, \boldsymbol{v}_{k}\right]$.

Suppose as well that $\boldsymbol{A}>0$.

- $\max _{\boldsymbol{X}^{\prime} \boldsymbol{B} \boldsymbol{X}=\boldsymbol{I}_{\ell}} \operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)=\max _{\boldsymbol{X}} \frac{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)}{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{B} \boldsymbol{X}\right)}=\prod_{i=1}^{\ell} \mu_{i}$.
  The solution is $\boldsymbol{X}=\left[\boldsymbol{v}_{1}, \ldots, \boldsymbol{v}_{\ell}\right]$.
- $\min _{\boldsymbol{X}^{\prime} \boldsymbol{B} \boldsymbol{X}=\boldsymbol{I}_{\ell}} \operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)=\min _{\boldsymbol{X}} \frac{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)}{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{B} \boldsymbol{X}\right)}=\prod_{i=1}^{\ell} \mu_{k-i+1}$.
  The solution is $\boldsymbol{X}=\left[\boldsymbol{v}_{k-\ell+1}, \ldots, \boldsymbol{v}_{k}\right]$.
- $\max _{\boldsymbol{X}^{\prime} \boldsymbol{B} \boldsymbol{X}=\boldsymbol{I}_{\ell}} \operatorname{det}\left(\boldsymbol{X}^{\prime}(\boldsymbol{I}-\boldsymbol{A}) \boldsymbol{X}\right)=\max _{\boldsymbol{X}} \frac{\operatorname{det}\left(\boldsymbol{X}^{\prime}(\boldsymbol{I}-\boldsymbol{A}) \boldsymbol{X}\right)}{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{B} \boldsymbol{X}\right)}=\prod_{i=1}^{\ell}\left(1-\mu_{k-i+1}\right)$.
  The solution is $\boldsymbol{X}=\left[\boldsymbol{v}_{k-\ell+1}, \ldots, \boldsymbol{v}_{k}\right]$.
- $\min _{\boldsymbol{X}^{\prime} \boldsymbol{B} \boldsymbol{X}=\boldsymbol{I}_{\ell}} \operatorname{det}\left(\boldsymbol{X}^{\prime}(\boldsymbol{I}-\boldsymbol{A}) \boldsymbol{X}\right)=\min _{\boldsymbol{X}} \frac{\operatorname{det}\left(\boldsymbol{X}^{\prime}(\boldsymbol{I}-\boldsymbol{A}) \boldsymbol{X}\right)}{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{B} \boldsymbol{X}\right)}=\prod_{i=1}^{\ell}\left(1-\mu_{i}\right)$.
  The solution is $\boldsymbol{X}=\left[\boldsymbol{v}_{1}, \ldots, \boldsymbol{v}_{\ell}\right]$.

**Proof.** Not proved in source.

**Note (printed slip).** In the first two bullet items, the denominators of the unconstrained Rayleigh quotients print $\boldsymbol{x}^{\prime}\boldsymbol{x}$; read $\boldsymbol{x}^{\prime}\boldsymbol{B}\boldsymbol{x}$.

**Note (addendum).** In the final two bullet items, $\operatorname{det}(\boldsymbol{X}^{\prime}(\boldsymbol{I}-\boldsymbol{A})\boldsymbol{X})$ is printed where the generalized eigenvalue shift $(\boldsymbol{B}-\boldsymbol{A})\boldsymbol{v}=\boldsymbol{B}\boldsymbol{v}(1-\mu)$ of Section A.14 requires $\operatorname{det}(\boldsymbol{X}^{\prime}(\boldsymbol{B}-\boldsymbol{A})\boldsymbol{X})$ (for $k=\ell=1$ with $A=2$ and $B=4$, $\mu_1=1/2$ and $(1-A)/B=-1/4\neq 1-\mu_1$), together with $\boldsymbol{B}-\boldsymbol{A}>0$ when $\ell\geq 2$.

**Note (addendum).** Mathematical completion (omitted proof of generalized Rayleigh, trace, and determinant extrema): Assume $1 \le \ell \le k$, symmetric $\boldsymbol{A}, \boldsymbol{B} \in \mathbb{R}^{k \times k}$ with $\boldsymbol{B} > 0$, $\boldsymbol{x} \in \mathbb{R}^{k} \setminus \{\boldsymbol{0}\}$, and $\operatorname{rank}(\boldsymbol{X}) = \ell$ for unconstrained $\boldsymbol{X} \in \mathbb{R}^{k \times \ell}$ (so $\boldsymbol{X}^{\prime}\boldsymbol{BX} > 0$ by `Theorem A.4` item 1). *Proof*: Let $\boldsymbol{B}^{1/2} > 0$ be the symmetric positive definite square root of $\boldsymbol{B}$ (`Definition (A.13 matrix square root)`), and set $\boldsymbol{S} := \boldsymbol{B}^{-1/2}\boldsymbol{AB}^{-1/2} = \boldsymbol{S}^{\prime}$. By `Result (A.14 properties of generalized eigenvalues and eigenvectors)`, $\boldsymbol{S} = \boldsymbol{HMH}^{\prime}$ where $\boldsymbol{M} = \operatorname{diag}(\mu_{1}, \dots, \mu_{k})$ ($\mu_{1} \ge \dots \ge \mu_{k}$) and $\boldsymbol{V} = [\boldsymbol{v}_{1}, \dots, \boldsymbol{v}_{k}] = \boldsymbol{B}^{-1/2}\boldsymbol{H}$ satisfies $\boldsymbol{V}^{\prime}\boldsymbol{BV} = \boldsymbol{I}_{k}$. Under the nonsingular bijections $\boldsymbol{y} := \boldsymbol{B}^{1/2}\boldsymbol{x} \in \mathbb{R}^{k} \setminus \{\boldsymbol{0}\}$ and $\boldsymbol{Y} := \boldsymbol{B}^{1/2}\boldsymbol{X} \in \mathbb{R}^{k \times \ell}$ (preserving $\operatorname{rank}(\boldsymbol{Y}) = \ell$), we have $\boldsymbol{x}^{\prime}\boldsymbol{Bx} = \boldsymbol{y}^{\prime}\boldsymbol{y}$, $\boldsymbol{x}^{\prime}\boldsymbol{Ax} = \boldsymbol{y}^{\prime}\boldsymbol{Sy}$, $\boldsymbol{X}^{\prime}\boldsymbol{BX} = \boldsymbol{Y}^{\prime}\boldsymbol{Y}$, and $\boldsymbol{X}^{\prime}\boldsymbol{AX} = \boldsymbol{Y}^{\prime}\boldsymbol{SY}$. Applying `Result (A.15 quadratic form and trace extrema)` to $(\boldsymbol{S}, \boldsymbol{y}, \boldsymbol{Y})$ yields bullets 1–4 (with corrected Rayleigh denominator $\boldsymbol{x}^{\prime}\boldsymbol{Bx}$; see printed-slip note), attained at $\boldsymbol{x} = \boldsymbol{B}^{-1/2}\boldsymbol{h}_{1} = \boldsymbol{v}_{1}$ (resp. $\boldsymbol{v}_{k}$) and $\boldsymbol{X} = \boldsymbol{B}^{-1/2}[\boldsymbol{h}_{1}, \dots, \boldsymbol{h}_{\ell}] = [\boldsymbol{v}_{1}, \dots, \boldsymbol{v}_{\ell}]$ (resp. $[\boldsymbol{v}_{k-\ell+1}, \dots, \boldsymbol{v}_{k}]$). When $\boldsymbol{A} \ge 0$ (in particular when $\boldsymbol{A} > 0$), item 1 of `Theorem A.4` gives $\boldsymbol{S} \ge 0$, so applying `Result (A.15 determinant extrema of quadratic forms)` to $(\boldsymbol{S}, \boldsymbol{Y})$ yields bullets 5–6; for the corrected shift $\boldsymbol{B} - \boldsymbol{A}$ under $\boldsymbol{B} - \boldsymbol{A} \ge 0$ when $\ell \ge 2$ (see addendum), $\boldsymbol{B}^{-1/2}(\boldsymbol{B} - \boldsymbol{A})\boldsymbol{B}^{-1/2} = \boldsymbol{I}_{k} - \boldsymbol{S} \ge 0$, so `Result (A.15 determinant extrema of quadratic forms)` applied to $\boldsymbol{I}_{k} - \boldsymbol{S}$ yields bullets 7–8.

**Note.** Section A.15 Extrema of Quadratic Forms. Source passage: Appendix_A/Appendix_A.md, lines 701-720; manuscript p. 969-970.

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L2820-L3119)

---

### Result (A.15 change-of-variables invariance of generalized determinant extrema)

**Depends on:** Definition (A.8 determinant), Definition (A.10 positive semi-definite and positive definite matrices), Theorem A.4, Result (A.15 generalized extrema of quadratic forms)

**Regime.** Deterministic; k x k real symmetric positive definite matrices A > 0, B > 0, and C > 0.

**Delivers.** Invariance of max_X and min_X of det(X'CACX)/det(X'CBCX) under congruent rescaling by C > 0.

**Statement.**
By change-of-variables we can re-express one eigenvalue problem in terms of another. For example, let $\boldsymbol{A}>0, \boldsymbol{B}>0$, and $\boldsymbol{C}>0$. Then

$$
\max _{\boldsymbol{X}} \frac{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{C} \boldsymbol{A} \boldsymbol{C} \boldsymbol{X}\right)}{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{C} \boldsymbol{B} \boldsymbol{C} \boldsymbol{X}\right)}=\max _{\boldsymbol{X}} \frac{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)}{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{B} \boldsymbol{X}\right)}
$$

and

$$
\min _{\boldsymbol{X}} \frac{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{C} \boldsymbol{A} \boldsymbol{C} \boldsymbol{X}\right)}{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{C} \boldsymbol{B} \boldsymbol{C} \boldsymbol{X}\right)}=\min _{\boldsymbol{X}} \frac{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{A} \boldsymbol{X}\right)}{\operatorname{det}\left(\boldsymbol{X}^{\prime} \boldsymbol{B} \boldsymbol{X}\right)} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (exact rank/invertibility hypotheses and omitted proof): Assume $1 \le \ell \le k$, symmetric $\boldsymbol{A} > 0$ (or $\boldsymbol{A} \ge 0$) and $\boldsymbol{B} > 0$ in $\mathbb{R}^{k \times k}$, symmetric $\boldsymbol{C} > 0$ in $\mathbb{R}^{k \times k}$, and optimize over $\boldsymbol{X} \in \mathbb{R}^{k \times \ell}$ of full column rank $\ell$ (so $\operatorname{det}(\boldsymbol{X}^{\prime}\boldsymbol{BX}) > 0$ and $\operatorname{det}(\boldsymbol{X}^{\prime}\boldsymbol{CBCX}) > 0$; nonsingularity of $\boldsymbol{C}$ is essential, as $\boldsymbol{C} = \boldsymbol{0}$ leaves $0/0$ undefined). *Proof*: Since $\boldsymbol{C} > 0$, $\boldsymbol{C} = \boldsymbol{C}^{\prime}$ is symmetric and nonsingular (`Theorem A.4` item 2), so $\boldsymbol{X}^{\prime}\boldsymbol{CACX} = (\boldsymbol{CX})^{\prime}\boldsymbol{A}(\boldsymbol{CX})$ and $\boldsymbol{X}^{\prime}\boldsymbol{CBCX} = (\boldsymbol{CX})^{\prime}\boldsymbol{B}(\boldsymbol{CX})$. Because $\boldsymbol{X} \mapsto \boldsymbol{Y} := \boldsymbol{CX}$ is a bijection of $\{\boldsymbol{X} \in \mathbb{R}^{k \times \ell} : \operatorname{rank}(\boldsymbol{X}) = \ell\}$ onto itself with inverse $\boldsymbol{Y} \mapsto \boldsymbol{C}^{-1}\boldsymbol{Y}$, the image sets of objective values $\{\frac{\operatorname{det}(\boldsymbol{X}^{\prime}\boldsymbol{CACX})}{\operatorname{det}(\boldsymbol{X}^{\prime}\boldsymbol{CBCX})} : \operatorname{rank}(\boldsymbol{X}) = \ell\}$ and $\{\frac{\operatorname{det}(\boldsymbol{Y}^{\prime}\boldsymbol{AY})}{\operatorname{det}(\boldsymbol{Y}^{\prime}\boldsymbol{BY})} : \operatorname{rank}(\boldsymbol{Y}) = \ell\}$ are identical, forcing equality of both their maxima ($\prod_{i=1}^{\ell} \mu_{i}$) and their minima ($\prod_{i=1}^{\ell} \mu_{k-i+1}$), with optimizers related by $\boldsymbol{X}_{*} = \boldsymbol{C}^{-1}\boldsymbol{Y}_{*}$ (more generally, for any nonsingular not-necessarily-symmetric $\boldsymbol{C}$, the same bijection proves invariance of $\operatorname{det}(\boldsymbol{X}^{\prime}\boldsymbol{C}^{\prime}\boldsymbol{ACX})/\operatorname{det}(\boldsymbol{X}^{\prime}\boldsymbol{C}^{\prime}\boldsymbol{BCX})$).

**Note.** Section A.15 Extrema of Quadratic Forms. Source passage: Appendix_A/Appendix_A.md, lines 722-732; manuscript p. 970.

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3121-L3169)

---

### Definition (A.16 Cholesky decomposition)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.8 determinant), Definition (A.10 positive semi-definite and positive definite matrices)

**Statement.**
For a $k \times k$ positive definite matrix $\boldsymbol{A}$ its **Cholesky decomposition** takes the form $\boldsymbol{A}=\boldsymbol{L} \boldsymbol{L}^{\prime}$ where $\boldsymbol{L}$ is **lower triangular** and full rank. A lower triangular matrix (also known as a **left triangular** matrix) takes the form

$$
\boldsymbol{L}=\left[\begin{array}{cccc}
L_{11} & 0 & \cdots & 0 \\
L_{21} & L_{22} & \cdots & 0 \\
\vdots & \vdots & \ddots & \vdots \\
L_{k 1} & L_{k 2} & \cdots & L_{k k}
\end{array}\right] .
$$

The diagonal elements of $\boldsymbol{L}$ are all strictly positive. The Cholesky decomposition is unique.

The decomposition is useful for a range of computations, especially when a matrix square root is required. Algorithms for computation are available in standard packages (for example, `chol` in either MATLAB or R).

Lower triangular matrices such as $\boldsymbol{L}$ have special properties. One is that its determinant equals the product of the diagonal elements.

**Note (addendum).** Mathematical completion (general inductive proof of existence and uniqueness of Cholesky factorization): Assume $k \ge 1$ and $\boldsymbol{A} > 0$ in $\mathbb{R}^{k \times k}$ (Horn and Johnson (2012, Corollary 7.2.9)). Note first that **uniqueness requires the positive-diagonal normalization $L_{ii} > 0$**: without $L_{ii} > 0$, replacing $\boldsymbol{L}$ by $\boldsymbol{LD}$ for any diagonal sign matrix $\boldsymbol{D} = \operatorname{diag}(s_{1}, \dots, s_{k})$ with $s_{i} \in \{-1, +1\}$ gives $2^{k}$ distinct full-rank lower-triangular factors satisfying $(\boldsymbol{LD})(\boldsymbol{LD})^{\prime} = \boldsymbol{LL}^{\prime} = \boldsymbol{A}$ (and if $\boldsymbol{A} \ge 0$ is singular, $\boldsymbol{A} = \boldsymbol{LL}^{\prime}$ with $L_{ii} \ge 0$ still exists but need not be unique, e.g., $\operatorname{diag}(0, 1) = \bigl[\begin{smallmatrix}0 & 0\\ \cos\theta & \sin\theta\end{smallmatrix}\bigr]\bigl[\begin{smallmatrix}0 & \cos\theta\\ 0 & \sin\theta\end{smallmatrix}\bigr]$ for $\theta \in (0, \pi)$). *Proof of existence and uniqueness under $L_{ii} > 0$* (by induction on $k$): For $k = 1$, $A_{11} = \boldsymbol{e}_{1}^{\prime}\boldsymbol{Ae}_{1} > 0$, so $L_{11}^{2} = A_{11}$ with $L_{11} > 0$ has the unique solution $L_{11} = \sqrt{A_{11}} > 0$. Suppose the claim holds for $k - 1 \ge 1$, and partition $\boldsymbol{A} = \bigl[\begin{smallmatrix}\boldsymbol{A}_{11} & \boldsymbol{a}_{12}\\ \boldsymbol{a}_{12}^{\prime} & a_{kk}\end{smallmatrix}\bigr]$ ($\boldsymbol{A}_{11} \in \mathbb{R}^{(k-1)\times(k-1)}$) and lower-triangular $\boldsymbol{L} = \bigl[\begin{smallmatrix}\boldsymbol{L}_{11} & \boldsymbol{0}\\ \boldsymbol{\ell}^{\prime} & \ell_{kk}\end{smallmatrix}\bigr]$ with $(\boldsymbol{L}_{11})_{ii} > 0$ and $\ell_{kk} > 0$. For every $\boldsymbol{u} \in \mathbb{R}^{k-1} \setminus \{\boldsymbol{0}\}$, $(\boldsymbol{u}^{\prime}, 0)\boldsymbol{A}(\boldsymbol{u}^{\prime}, 0)^{\prime} = \boldsymbol{u}^{\prime}\boldsymbol{A}_{11}\boldsymbol{u} > 0$, so $\boldsymbol{A}_{11} > 0$. Equating blocks in $\boldsymbol{A} = \boldsymbol{LL}^{\prime} = \bigl[\begin{smallmatrix}\boldsymbol{L}_{11}\boldsymbol{L}_{11}^{\prime} & \boldsymbol{L}_{11}\boldsymbol{\ell}\\ \boldsymbol{\ell}^{\prime}\boldsymbol{L}_{11}^{\prime} & \boldsymbol{\ell}^{\prime}\boldsymbol{\ell} + \ell_{kk}^{2}\end{smallmatrix}\bigr]$ yields three forced equations: (i) $\boldsymbol{L}_{11}\boldsymbol{L}_{11}^{\prime} = \boldsymbol{A}_{11}$ with $(\boldsymbol{L}_{11})_{ii} > 0$, which by the induction hypothesis has a unique lower-triangular solution $\boldsymbol{L}_{11}$ (nonsingular since $\operatorname{det}\boldsymbol{L}_{11} = \prod_{i=1}^{k-1}(\boldsymbol{L}_{11})_{ii} > 0$ by `Theorem A.1` item 10); (ii) $\boldsymbol{L}_{11}\boldsymbol{\ell} = \boldsymbol{a}_{12}$, uniquely solved by $\boldsymbol{\ell} = \boldsymbol{L}_{11}^{-1}\boldsymbol{a}_{12}$; and (iii) $\ell_{kk}^{2} = a_{kk} - \boldsymbol{\ell}^{\prime}\boldsymbol{\ell} = a_{kk} - \boldsymbol{a}_{12}^{\prime}(\boldsymbol{L}_{11}\boldsymbol{L}_{11}^{\prime})^{-1}\boldsymbol{a}_{12} = a_{kk} - \boldsymbol{a}_{12}^{\prime}\boldsymbol{A}_{11}^{-1}\boldsymbol{a}_{12}$. Testing $\boldsymbol{A} > 0$ at $\boldsymbol{c} := (-\boldsymbol{a}_{12}^{\prime}\boldsymbol{A}_{11}^{-1}, 1)^{\prime} \ne \boldsymbol{0}$ gives $0 < \boldsymbol{c}^{\prime}\boldsymbol{Ac} = a_{kk} - \boldsymbol{a}_{12}^{\prime}\boldsymbol{A}_{11}^{-1}\boldsymbol{a}_{12}$, so $\ell_{kk} > 0$ is uniquely determined as $\ell_{kk} = \sqrt{a_{kk} - \boldsymbol{\ell}^{\prime}\boldsymbol{\ell}} > 0$ (and $\operatorname{det}\boldsymbol{L} = \prod_{i=1}^{k} L_{ii} > 0$ ensures $\operatorname{rank}(\boldsymbol{L}) = k$).

**Note.** States without general proof that $\boldsymbol{L}$ has strictly positive diagonal elements and that the Cholesky decomposition $\boldsymbol{A}=\boldsymbol{L}\boldsymbol{L}^{\prime}$ is unique; Example (A.16 Cholesky decomposition for k equal 3) works out the column-by-column algorithmic construction for $k=3$. Section A.16 Cholesky Decomposition. Source passage: Appendix_A/Appendix_A.md, lines 736-751; manuscript p. 970-971.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.17 existence of the QR decomposition)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Theorem A.4, Definition (A.16 Cholesky decomposition)

**Regime.** Deterministic; k x r real matrix A with k >= r and full column rank r.

**Delivers.** QR decomposition A = QR with k x r orthonormal Q and r x r full-rank upper-triangular (right-triangular) R.

**Statement.**
Let $\boldsymbol{A}$ be an $k \times r$ matrix, with $k \geq r$ and rank $r$. The QR decomposition of $\boldsymbol{A}$ is $\boldsymbol{A}=\boldsymbol{Q} \boldsymbol{R}$ where $\boldsymbol{Q}$ is a $k \times r$ orthonormal matrix and $\boldsymbol{R}$ is a $r \times r$ full rank **upper triangular** matrix (also known as a **right triangular** matrix).

**Proof.**
To show that the QR decomposition exists, observe that $\boldsymbol{A}^{\prime} \boldsymbol{A}$ is $r \times r$ and positive definite. Apply the Cholesky decomposition to find $\boldsymbol{A}^{\prime} \boldsymbol{A}=\boldsymbol{L} \boldsymbol{L}^{\prime}$ where $\boldsymbol{L}$ is lower triangular and full rank. We then set $\boldsymbol{Q}=\boldsymbol{A}\left(\boldsymbol{L}^{\prime}\right)^{-1}$ and $\boldsymbol{R}=\boldsymbol{L}^{\prime}$. The matrix $\boldsymbol{R}$ is upper triangular by construction. Also,

$$
\boldsymbol{Q}^{\prime} \boldsymbol{Q}=\left(\boldsymbol{L}^{\prime}\right)^{-1 \prime} \boldsymbol{A}^{\prime} \boldsymbol{A}\left(\boldsymbol{L}^{\prime}\right)^{-1}=\boldsymbol{L}^{-1} \boldsymbol{L} \boldsymbol{L}^{\prime}\left(\boldsymbol{L}^{\prime}\right)^{-1}=\boldsymbol{I}_{k}
$$

so $\boldsymbol{Q}$ is orthonormal as claimed.

**Note (printed slip).** The displayed verification of $\boldsymbol{Q}^{\prime}\boldsymbol{Q}$ prints $=\boldsymbol{I}_{k}$ at the right-hand end; since $\boldsymbol{Q}$ is $k\times r$, read $=\boldsymbol{I}_{r}$.

**Note (addendum).** Mathematical completion (audit of Cholesky proof, uniqueness under $R_{ii} > 0$, and Gram–Schmidt full-rank condition): Assume $1 \le r \le k$ and $\boldsymbol{A} \in \mathbb{R}^{k \times r}$ has full column rank $\operatorname{rank}(\boldsymbol{A}) = r$ (Horn and Johnson (2012, Theorem 2.1.14)). (1) *Audit of printed proof*: Because $\operatorname{rank}(\boldsymbol{A}) = r$ and $\boldsymbol{I}_{k} > 0$, item 1 of `Theorem A.4` implies $\boldsymbol{A}^{\prime}\boldsymbol{A} = \boldsymbol{A}^{\prime}\boldsymbol{I}_{k}\boldsymbol{A} > 0$, justifying `Definition (A.16 Cholesky decomposition)` ($\boldsymbol{A}^{\prime}\boldsymbol{A} = \boldsymbol{LL}^{\prime}$ with lower-triangular $\boldsymbol{L} \in \mathbb{R}^{r \times r}$ having $L_{ii} > 0$); setting $\boldsymbol{R} := \boldsymbol{L}^{\prime}$ (upper triangular with $R_{ii} = L_{ii} > 0$, hence nonsingular) and $\boldsymbol{Q} := \boldsymbol{AR}^{-1} \in \mathbb{R}^{k \times r}$ gives $\boldsymbol{QR} = \boldsymbol{A}$ and $\boldsymbol{Q}^{\prime}\boldsymbol{Q} = (\boldsymbol{L}^{-1})\boldsymbol{LL}^{\prime}(\boldsymbol{L}^{\prime})^{-1} = \boldsymbol{I}_{r}$ (see printed-slip note). (2) *Uniqueness*: Requiring $R_{ii} > 0$ ($1 \le i \le r$) makes $\boldsymbol{A} = \boldsymbol{QR}$ **unique**: if $\boldsymbol{A} = \boldsymbol{Q}_{1}\boldsymbol{R}_{1} = \boldsymbol{Q}_{2}\boldsymbol{R}_{2}$ with $\boldsymbol{Q}_{m}^{\prime}\boldsymbol{Q}_{m} = \boldsymbol{I}_{r}$ and upper-triangular $\boldsymbol{R}_{m}$ having positive diagonals, then $\boldsymbol{A}^{\prime}\boldsymbol{A} = \boldsymbol{R}_{1}^{\prime}\boldsymbol{R}_{1} = \boldsymbol{R}_{2}^{\prime}\boldsymbol{R}_{2}$ gives two Cholesky factorizations $(\boldsymbol{R}_{m}^{\prime})(\boldsymbol{R}_{m}^{\prime})^{\prime}$ with positive diagonals, so uniqueness in `Definition (A.16 Cholesky decomposition)` forces $\boldsymbol{R}_{1} = \boldsymbol{R}_{2}$ and $\boldsymbol{Q}_{1} = \boldsymbol{AR}_{1}^{-1} = \boldsymbol{Q}_{2}$ (without $R_{ii} > 0$, $(\boldsymbol{QD}, \boldsymbol{DR})$ for $\boldsymbol{D} = \operatorname{diag}(\pm 1, \dots, \pm 1)$ yields $2^{r}$ factorizations). (3) *Gram–Schmidt well-posedness*: Sequentially setting $\boldsymbol{u}_{j} := \boldsymbol{a}_{j} - \sum_{i=1}^{j-1}(\boldsymbol{q}_{i}^{\prime}\boldsymbol{a}_{j})\boldsymbol{q}_{i}$, $r_{jj} := \|\boldsymbol{u}_{j}\|$, $\boldsymbol{q}_{j} := \boldsymbol{u}_{j}/r_{jj}$, and $r_{ij} := \boldsymbol{q}_{i}^{\prime}\boldsymbol{a}_{j}$ ($i < j$) avoids division by zero ($r_{jj} > 0$ for all $j$) **if and only if** the columns $\boldsymbol{a}_{1}, \dots, \boldsymbol{a}_{r}$ are linearly independent ($\operatorname{rank}(\boldsymbol{A}) = r$), whereas Householder reflections construct a *full* factorization $\boldsymbol{A} = \tilde{\boldsymbol{Q}}\tilde{\boldsymbol{R}}$ ($\tilde{\boldsymbol{Q}} \in \mathbb{R}^{k \times k}$ orthogonal, $\tilde{\boldsymbol{R}} \in \mathbb{R}^{k \times r}$ upper triangular, allowing zero diagonals) even when $\operatorname{rank}(\boldsymbol{A}) < r$.

**Note.** The constructive existence proof ('To show that the QR decomposition exists, ...') immediately follows the defining statement. The closing paragraph of Section A.17 remarks that numerical implementations use the Gram-Schmidt or Householder algorithms rather than forming $\boldsymbol{A}^{\prime}\boldsymbol{A}$. Section A.17 QR Decomposition. Source passage: Appendix_A/Appendix_A.md, lines 809-809; proof lines 811-817; manuscript p. 971-972.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1582-L1645)

---

### Definition (A.18 linear system of equations)

**Depends on:** Definition (A.4 matrix multiplication), Definition (A.6 matrix rank nonsingularity and inverse)

**Statement.**
A linear system of $k$ equations with $k$ unknowns is

$$
\begin{aligned}
a_{11} b_{1}+a_{12} b_{2}+\cdots+a_{1 k} b_{k} & =c_{1} \\
a_{21} b_{1}+a_{22} b_{2}+\cdots+a_{2 k} b_{k} & =c_{2} \\
\vdots & \\
a_{k 1} b_{1}+a_{k 2} b_{2}+\cdots+a_{k k} b_{k} & =c_{k}
\end{aligned}
$$

or in matrix notation

$$
\boldsymbol{A} \boldsymbol{b}=\boldsymbol{c} \tag{A.13}
$$

where $\boldsymbol{A}$ is $k \times k$, and $\boldsymbol{b}$ and $\boldsymbol{c}$ are $k \times 1$. If $\boldsymbol{A}$ is full rank then the solution $\boldsymbol{b}=\boldsymbol{A}^{-1} \boldsymbol{c}$ is unique. In this section we describe three algorithms to numerically find the solution $\boldsymbol{b}$. The first uses Gaussian elimination, the second uses the QR decomposition, and the third uses the Cholesky decomposition.

**Note (addendum).** Mathematical completion: Complete solvability trichotomy for $\boldsymbol{Ab} = \boldsymbol{c}$ with $\boldsymbol{A} \in \mathbb{R}^{k \times k}$ and $\boldsymbol{c} \in \mathbb{R}^{k}$ (Horn and Johnson (2012, Section 0.4.2); Magnus and Neudecker (2019, Theorem 2.11) and Magnus and Neudecker (2019, Theorem 2.12)): (i) if $\operatorname{rank}(\boldsymbol{A}) = k$, `Definition (A.6 matrix rank nonsingularity and inverse)` gives a unique solution $\boldsymbol{b} = \boldsymbol{A}^{-1}\boldsymbol{c}$ for every $\boldsymbol{c} \in \mathbb{R}^{k}$ (since $\boldsymbol{Ab} = \boldsymbol{c} \iff \boldsymbol{A}^{-1}\boldsymbol{Ab} = \boldsymbol{A}^{-1}\boldsymbol{c}$); (ii) if $\operatorname{rank}(\boldsymbol{A}) < k$ and $\boldsymbol{c} \notin \operatorname{col}(\boldsymbol{A})$ (equivalently $\operatorname{rank}([\boldsymbol{A}\mid\boldsymbol{c}]) = \operatorname{rank}(\boldsymbol{A}) + 1$ or $\boldsymbol{AA}^{-}\boldsymbol{c} \ne \boldsymbol{c}$), no solution exists; (iii) if $\operatorname{rank}(\boldsymbol{A}) < k$ and $\boldsymbol{c} \in \operatorname{col}(\boldsymbol{A})$ ($\operatorname{rank}([\boldsymbol{A}\mid\boldsymbol{c}]) = \operatorname{rank}(\boldsymbol{A})$, i.e., $\boldsymbol{AA}^{-}\boldsymbol{c} = \boldsymbol{c}$), infinitely many solutions exist, parameterized by the affine subspace $\boldsymbol{b} = \boldsymbol{A}^{-}\boldsymbol{c} + (\boldsymbol{I}_{k} - \boldsymbol{A}^{-}\boldsymbol{A})\boldsymbol{q}$ ($\boldsymbol{q} \in \mathbb{R}^{k}$).

**Note.** Section A.18 Solving Linear Systems. Source passage: Appendix_A/Appendix_A.md, lines 823-840; manuscript p. 972.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Procedure (A.18 Gauss-Jordan elimination)

**Depends on:** Definition (A.1 identity matrix), Definition (A.1 partitioned matrix), Definition (A.18 linear system of equations)

**Statement.**
(1) Solving by **Gaussian elimination**

The solution $\boldsymbol{b}$ in (A.13) is invariant to row operations; including multiplying an equation by nonzero numbers, and adding and subtracting equations from one another. To exploit this insight combine the known constants $\boldsymbol{A}$ and $\boldsymbol{c}$ into a $k \times(k+1)$ augmented matrix

$$
[\boldsymbol{A} \mid \boldsymbol{c}] . \tag{A.14}
$$

The row operations described above are the same as multiplying rows of $[\boldsymbol{A} \mid \boldsymbol{c}]$ by non-zero numbers and adding and subtracting rows of $[\boldsymbol{A} \mid \boldsymbol{c}]$ from one another. Such operations do not change the solution $\boldsymbol{b}$. Gaussian elimination works by applying row operations to $[\boldsymbol{A} \mid \boldsymbol{c}]$ until the left section equals the identity matrix $\boldsymbol{I}_{k}$ and thus equals

$$
\left[\boldsymbol{I}_{k} \mid \boldsymbol{d}\right] . \tag{A.15}
$$

Since row operations do not alter the solution, this means that the solution $\boldsymbol{b}$ in (A.13) also satisfies $\boldsymbol{I}_{k} \boldsymbol{b}=\boldsymbol{d}$ which implies $\boldsymbol{b}=\boldsymbol{d}$. Thus the solution $\boldsymbol{b}$ can be found as the right-most vector $\boldsymbol{d}$ in (A.15).

The Gauss-Jordan algorithm implements a sequence of row operations which obtains the solution for any pair (A.14) such that $\boldsymbol{A}$ is full rank. The algorithm is as follows.

For $r=1, \ldots, k$ :

1. Divide the elements of row $r$ by $a_{r r}$. Thus make the changes
    (a) $a_{r i} \mapsto a_{r i} / a_{r r}$ for $i=1, \ldots, k$
    (b) $c_{r} \mapsto c_{r} / a_{r r}$
2. For rows $j \neq r$, subtract $a_{j r}$ times row $r$ from row $j$. Thus make the changes
    (a) $a_{j i} \mapsto a_{j i}-a_{j r} a_{r i}$ for $i=1, \ldots, k$
    (b) $c_{j} \mapsto c_{j}-a_{j r} c_{r}$

**Referenced equations:**

$$
\boldsymbol{A} \boldsymbol{b}=\boldsymbol{c} \tag{A.13}
$$

**Proof.**
Each pair of operations transforms a column of the matrix $\boldsymbol{A}$ into an column of the identity matrix $\boldsymbol{I}_{k}$, starting with the first column and working sequentially to the right. The first operation (dividing by $a_{r r}$ ) normalizes the $r^{th}$ diagonal element to unity. The second set of operations makes row operations to transform the remaining elements of the $r^{th}$ column to equal zero. Since the previous columns are unit vectors they are unaffected by these operations.

**Note (addendum).** The text states that the algorithm obtains the solution for any full-rank $\boldsymbol{A}$, but Step 1 divides row $r$ by $a_{rr}$ without partial pivoting (row swapping); when a pivot $a_{rr}=0$ occurs (for example, $\boldsymbol{A}=\bigl[\begin{smallmatrix}0 & 1\\ 1 & 0\end{smallmatrix}\bigr]$), a row exchange with some $j>r$ satisfying $a_{jr}\neq 0$ is required before dividing.

**Note (addendum).** Mathematical completion (elementary-matrix invariance and partial-pivoting invariant): Each elementary row operation—scaling row $r$ by $\alpha \ne 0$, adding $\beta$ times row $r$ to row $j \ne r$, or swapping rows $r$ and $j$—equals left-multiplication of $[\boldsymbol{A}\mid\boldsymbol{c}]$ by a nonsingular elementary matrix $\boldsymbol{E}_{m} \in \mathbb{R}^{k \times k}$ (Horn and Johnson (2012, Section 0.4.3)): $\boldsymbol{D}_{r}(\alpha) = \boldsymbol{I}_{k} + (\alpha - 1)\boldsymbol{e}_{r}\boldsymbol{e}_{r}^{\prime}$ ($\boldsymbol{D}_{r}(\alpha)^{-1} = \boldsymbol{D}_{r}(\alpha^{-1})$), $\boldsymbol{T}_{jr}(\beta) = \boldsymbol{I}_{k} + \beta\boldsymbol{e}_{j}\boldsymbol{e}_{r}^{\prime}$ ($\boldsymbol{T}_{jr}(\beta)^{-1} = \boldsymbol{T}_{jr}(-\beta)$), or $\boldsymbol{P}_{rj} = \boldsymbol{I}_{k} - (\boldsymbol{e}_{r} - \boldsymbol{e}_{j})(\boldsymbol{e}_{r} - \boldsymbol{e}_{j})^{\prime}$ ($\boldsymbol{P}_{rj}^{-1} = \boldsymbol{P}_{rj}$). Setting $\boldsymbol{E} := \boldsymbol{E}_{M}\cdots\boldsymbol{E}_{1}$ (nonsingular), $\boldsymbol{Ab} = \boldsymbol{c} \iff \boldsymbol{EAb} = \boldsymbol{Ec}$, so reducing $[\boldsymbol{A}\mid\boldsymbol{c}]$ to $[\boldsymbol{I}_{k}\mid\boldsymbol{d}]$ forces $\boldsymbol{E} = \boldsymbol{A}^{-1}$ and $\boldsymbol{d} = \boldsymbol{Ec} = \boldsymbol{A}^{-1}\boldsymbol{c}$. Without row swaps (see addendum), unpivoted Gauss–Jordan executes without division by zero ($a_{rr} \ne 0$ at every step $r = 1, \dots, k$) **if and only if** all leading principal minors of the original matrix satisfy $\operatorname{det}(\boldsymbol{A}_{1:r,1:r}) \ne 0$ for $r = 1, \dots, k$ (since row operations within rows $1, \dots, r$ leave $\operatorname{det}(\boldsymbol{A}_{1:r,1:r})$ non-zero up to scaling, making the unnormalized $r$-th pivot $\operatorname{det}(\boldsymbol{A}_{1:r,1:r})/\operatorname{det}(\boldsymbol{A}_{1:r-1,1:r-1})$). For arbitrary nonsingular $\boldsymbol{A}$, inserting *partial pivoting* before Step 1—pick $j_{*} \in \arg\max_{r \le j \le k} |a_{jr}|$ and swap rows $r$ and $j_{*}$—guarantees $|a_{j_{*}r}| > 0$ at every stage $r$: because columns $1, \dots, r - 1$ have already been reduced to $[\boldsymbol{e}_{1}, \dots, \boldsymbol{e}_{r-1}]$, vanishing of $a_{jr}$ for all $j \ge r$ would place column $r$ inside $\operatorname{span}\{\boldsymbol{e}_{1}, \dots, \boldsymbol{e}_{r-1}\}$, contradicting $\operatorname{rank}(\boldsymbol{EA}) = \operatorname{rank}(\boldsymbol{A}) = k$.

**Note.** The paragraph immediately following the loop explains how each step reduces column $r$ to the $r$-th unit vector without altering previous columns, complementing the row-operation invariance explanation in the statement. Section A.18 Solving Linear Systems. Source passage: Appendix_A/Appendix_A.md, lines 842-867; proof lines 869-869; manuscript p. 972-973.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Procedure (A.18 QR solution method for linear systems)

**Depends on:** Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Result (A.17 existence of the QR decomposition), Definition (A.18 linear system of equations)

**Statement.**
(2) Solving by **QR Decomposition**

First, compute the QR decomposition $\boldsymbol{A}=\boldsymbol{Q} \boldsymbol{R}$ where $\boldsymbol{Q}$ is a $k \times k$ orthogonal matrix, and $\boldsymbol{R}$ is $k \times k$ and upper triangular. This is is done numerically (typically by the Householder algorithm) as described in Section A.17. This means that (A.13) can be written as $\boldsymbol{Q} \boldsymbol{R} \boldsymbol{b}=\boldsymbol{c}$. Premultiplying by $\boldsymbol{Q}^{\prime}$ and observing $\boldsymbol{Q}^{\prime} \boldsymbol{Q}=\boldsymbol{I}_{k}$ we obtain $\boldsymbol{R} \boldsymbol{b}=\boldsymbol{Q}^{\prime} \boldsymbol{c} \stackrel{\text { def }}{=} \boldsymbol{d}$. This system can be written as

$$
\begin{aligned}
r_{11} b_{1}+r_{12} b_{2}+\cdots+r_{1, k-1} b_{k-2}+r_{1 k} b_{k} & =d_{1} \\
r_{22} b_{2}+\cdots+r_{2, k-1} b_{k-2}+r_{2 k} b_{k} & =d_{2} \\
\vdots & \\
r_{k-1, k-1} b_{k-2}+r_{k-1, k} b_{k} & =d_{k-1} \\
r_{k k} b_{k} & =d_{k} .
\end{aligned}
$$

This can be solved by **backwards recursion**

$$
\begin{aligned}
b_{k} & =d_{k} / r_{k k} \\
b_{k-1} & =\left(d_{k-1}-r_{k-1, k} b_{k}\right) / r_{k-1, k-1} \\
& \vdots \\
b_{1} & =\left(d_{1}-r_{12} b_{2}-\cdots-r_{1 k} b_{k}\right) / r_{11} .
\end{aligned}
$$

To summarize, the **QR solution method** is

1. Numerically compute the QR decomposition $\boldsymbol{A}=\boldsymbol{Q} \boldsymbol{R}$.
2. Calculate $\boldsymbol{d}=\boldsymbol{Q}^{\prime} \boldsymbol{c}$.
3. Solve for $\boldsymbol{b}$ by backward recursion.

**Referenced equations:**

$$
\boldsymbol{A} \boldsymbol{b}=\boldsymbol{c} \tag{A.13}
$$

**Note (printed slip).** In the expanded upper-triangular system $\boldsymbol{R}\boldsymbol{b}=\boldsymbol{d}$, the $(k-1)$-th column terms print $r_{1,k-1}b_{k-2}$, $r_{2,k-1}b_{k-2}$, and $r_{k-1,k-1}b_{k-2}$; read $b_{k-1}$ in place of $b_{k-2}$ in all three rows.

**Note (addendum).** Mathematical completion: Well-posedness of Step 3 (backward recursion without division by zero) requires $\operatorname{rank}(\boldsymbol{A}) = k$: given nonsingular $\boldsymbol{A} = \boldsymbol{QR}$ with orthogonal $\boldsymbol{Q} \in \mathbb{R}^{k \times k}$ ($\boldsymbol{Q}^{\prime}\boldsymbol{Q} = \boldsymbol{I}_{k}$, $\operatorname{det}\boldsymbol{Q} = \pm 1$) and upper-triangular $\boldsymbol{R} = (r_{ij}) \in \mathbb{R}^{k \times k}$, items 3, 9, 10, and 11 of `Theorem A.1` yield $0 \ne \operatorname{det}\boldsymbol{A} = (\operatorname{det}\boldsymbol{Q})(\operatorname{det}\boldsymbol{R}) = (\pm 1)\prod_{j=1}^{k} r_{jj}$, which guarantees $r_{jj} \ne 0$ for every $j = 1, \dots, k$. Consequently, setting $\boldsymbol{d} := \boldsymbol{Q}^{\prime}\boldsymbol{c}$, the backward recursion $b_{k} = d_{k}/r_{kk}$ and $b_{j} = (d_{j} - \sum_{m=j+1}^{k} r_{jm}b_{m})/r_{jj}$ for $j = k - 1, k - 2, \dots, 1$ (correcting the printed $b_{k-2}$ typo noted in the printed-slip remark) is well-defined and uniquely computes $\boldsymbol{b} = \boldsymbol{R}^{-1}\boldsymbol{Q}^{\prime}\boldsymbol{c} = \boldsymbol{A}^{-1}\boldsymbol{c}$.

**Note.** Section A.18 Solving Linear Systems. Source passage: Appendix_A/Appendix_A.md, lines 871-900; manuscript p. 973.

---

### Procedure (A.18 Cholesky solution method for positive definite linear systems)

**Depends on:** Definition (A.10 positive semi-definite and positive definite matrices), Definition (A.16 Cholesky decomposition), Definition (A.18 linear system of equations), Procedure (A.18 QR solution method for linear systems)

**Statement.**
(3) Solving by **Cholesky Decomposition** for positive definite $\boldsymbol{A}$

First, compute the Cholesky decomposition $\boldsymbol{A}=\boldsymbol{L} \boldsymbol{R}$ where $\boldsymbol{L}$ is $k \times k$ and lower triangular, and $\boldsymbol{R}=\boldsymbol{L}^{\prime}$ is upper triangular. This is is done numerically as described in Section A.16. This means that (A.13) can be written as $\boldsymbol{L} \boldsymbol{R} \boldsymbol{b}=\boldsymbol{c}$ or $\boldsymbol{L} \boldsymbol{d}=\boldsymbol{c}$ where $\boldsymbol{d}=\boldsymbol{R} \boldsymbol{b}$. The vector $\boldsymbol{d}$ can be solved from $\boldsymbol{L}$ and $\boldsymbol{c}$ using **forward recursion**. The equation $\boldsymbol{R} \boldsymbol{b}=\boldsymbol{d}$ can then be solved for $\boldsymbol{b}$ by backwards recursion.

**Referenced equations:**

$$
\boldsymbol{A} \boldsymbol{b}=\boldsymbol{c} \tag{A.13}
$$

**Note (addendum).** Mathematical completion: Assume $\boldsymbol{A} \in \mathbb{R}^{k \times k}$ is symmetric positive definite ($\boldsymbol{A} > 0$; if $\boldsymbol{A}$ is symmetric indefinite or singular, `Definition (A.16 Cholesky decomposition)` does not apply, e.g., $\boldsymbol{A} = \operatorname{diag}(1, -1)$ is nonsingular yet has no real $\boldsymbol{LL}^{\prime}$ factorization). By `Definition (A.16 Cholesky decomposition)`, $\boldsymbol{A} = \boldsymbol{LL}^{\prime}$ where $\boldsymbol{L} = (L_{ij}) \in \mathbb{R}^{k \times k}$ is lower triangular with strictly positive diagonal entries $L_{jj} > 0$ for every $j = 1, \dots, k$ (and $\boldsymbol{R} := \boldsymbol{L}^{\prime}$ has $R_{jm} = L_{mj}$ and $R_{jj} = L_{jj} > 0$). Explicitly, *forward recursion* solves $\boldsymbol{Ld} = \boldsymbol{c}$ via $d_{1} = c_{1}/L_{11}$ and $d_{j} = (c_{j} - \sum_{m=1}^{j-1} L_{jm}d_{m})/L_{jj}$ for $j = 2, \dots, k$, and *backward recursion* solves $\boldsymbol{L}^{\prime}\boldsymbol{b} = \boldsymbol{d}$ via $b_{k} = d_{k}/L_{kk}$ and $b_{j} = (d_{j} - \sum_{m=j+1}^{k} L_{mj}b_{m})/L_{jj}$ for $j = k - 1, \dots, 1$; since every $L_{jj} > 0$, neither recursion ever divides by zero, uniquely yielding $\boldsymbol{b} = (\boldsymbol{L}^{\prime})^{-1}\boldsymbol{L}^{-1}\boldsymbol{c} = \boldsymbol{A}^{-1}\boldsymbol{c}$.

**Note.** The closing paragraph of Section A.18 compares the three algorithms: Cholesky is preferred when $\boldsymbol{A}>0$ (most efficient and stable), QR when $\boldsymbol{A}$ is not positive definite (most stable), and Gauss-Jordan is simplest to program. Section A.18 Solving Linear Systems. Source passage: Appendix_A/Appendix_A.md, lines 902-904; manuscript p. 973.

---

### Procedure (A.19 algorithmic matrix inversion)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.16 Cholesky decomposition), Result (A.17 existence of the QR decomposition), Procedure (A.18 Gauss-Jordan elimination), Procedure (A.18 QR solution method for linear systems), Procedure (A.18 Cholesky solution method for positive definite linear systems)

**Statement.**
Numerical methods for solving linear systems can be used to calculate the inverse of a full-rank $k \times k$ matrix $\boldsymbol{A}$. Let $\boldsymbol{B}=\boldsymbol{A}^{-1}$ be the inverse of $\boldsymbol{A}$. The matrices satisfy $\boldsymbol{A} \boldsymbol{B}=\boldsymbol{I}_{k}$ which is a matrix generalization of (A.13). The goal is to solve this system to obtain $\boldsymbol{B}$. We describe three methods.

1. Solving by Gaussian elimination:
   Replace $\boldsymbol{c}$ in (A.14) with $\boldsymbol{I}_{k}$ and apply the Gauss-Jordan elimination algorithm. The solution is $\boldsymbol{B}$.
2. Solving by QR decomposition:
   Numerically compute the QR decomposition $\boldsymbol{A}=\boldsymbol{Q} \boldsymbol{R}$. This implies $\boldsymbol{Q} \boldsymbol{R} \boldsymbol{B}=\boldsymbol{I}_{k}$. Premultiplying by $\boldsymbol{Q}^{\prime}$ and observing $\boldsymbol{Q}^{\prime} \boldsymbol{Q}=\boldsymbol{I}_{k}$ we obtain $\boldsymbol{R} \boldsymbol{B}=\boldsymbol{Q}^{\prime}$. Write $\boldsymbol{B}=\left[\boldsymbol{b}_{1}, \ldots, \boldsymbol{b}_{k}\right]$ and $\boldsymbol{Q}^{\prime}=\left[\boldsymbol{q}_{1}, \ldots, \boldsymbol{q}_{k}\right]$. For $j=1, \ldots, k, \boldsymbol{R} \boldsymbol{b}_{j}=\boldsymbol{q}_{j}$. Since $\boldsymbol{R}$ is upper triangular the vector $\boldsymbol{b}_{j}$ can be found by backwards recursion as described in Section A.18.
3. Solving by Cholesky decomposition for positive definite $\boldsymbol{A}$:
   Compute the Cholesky decomposition $\boldsymbol{A}=\boldsymbol{L} \boldsymbol{R}$ where $\boldsymbol{L}$ is $k \times k$ and lower triangular and $\boldsymbol{R}=\boldsymbol{L}^{\prime}$ is upper triangular. This implies $\boldsymbol{L} \boldsymbol{R} \boldsymbol{B}=\boldsymbol{I}_{k}$ or $\boldsymbol{L} \boldsymbol{C}=\boldsymbol{I}_{k}$ where $\boldsymbol{C}=\boldsymbol{R} \boldsymbol{B}$. Applying forward recursion one column at a time we can solve for $\boldsymbol{C}$. We then have $\boldsymbol{R} \boldsymbol{B}=\boldsymbol{C}$. Applying backwards recursion one column at a time we can solve for $\boldsymbol{B}$.

**Referenced equations:**

$$
\boldsymbol{A} \boldsymbol{b}=\boldsymbol{c} \tag{A.13}
$$

$$
[\boldsymbol{A} \mid \boldsymbol{c}] . \tag{A.14}
$$

**Note (addendum).** Mathematical completion: Assume $\boldsymbol{A} \in \mathbb{R}^{k \times k}$ has full rank $k$ (`Definition (A.6 matrix rank nonsingularity and inverse)`), so solving the $k$ linear systems $\boldsymbol{Ab}_{j} = \boldsymbol{e}_{j}$ ($1 \le j \le k$) for $\boldsymbol{B} = [\boldsymbol{b}_{1}, \dots, \boldsymbol{b}_{k}]$ satisfies $\boldsymbol{AB} = \boldsymbol{I}_{k}$, which automatically implies $\boldsymbol{BA} = \boldsymbol{I}_{k}$ and $\boldsymbol{B} = \boldsymbol{A}^{-1}$ because left and right inverses coincide on finite-dimensional square matrices (`Definition (A.6 matrix rank nonsingularity and inverse)`). Method-specific preconditions: (1) Gauss–Jordan on $[\boldsymbol{A}\mid\boldsymbol{I}_{k}]$ requires partial pivoting (row exchanges on the full $k \times 2k$ augmented matrix) whenever any leading principal minor $\operatorname{det}(\boldsymbol{A}_{1:r,1:r}) = 0$ (`Procedure (A.18 Gauss-Jordan elimination)`); (2) QR inversion applies to every nonsingular $\boldsymbol{A} \in \mathbb{R}^{k \times k}$ with $r_{jj} \ne 0$ guaranteed (`Procedure (A.18 QR solution method for linear systems)`); (3) Cholesky inversion requires $\boldsymbol{A} > 0$ (`Procedure (A.18 Cholesky solution method for positive definite linear systems)`), where $\boldsymbol{LC} = \boldsymbol{I}_{k}$ yields lower-triangular $\boldsymbol{C} = \boldsymbol{L}^{-1}$ ($C_{ij} = 0$ for $i < j$, $C_{jj} = L_{jj}^{-1}$) and $\boldsymbol{B} = \boldsymbol{C}^{\prime}\boldsymbol{C} = (\boldsymbol{L}^{-1})^{\prime}\boldsymbol{L}^{-1}$.

**Note.** Section A.19 Algorithmic Matrix Inversion. Source passage: Appendix_A/Appendix_A.md, lines 910-917; manuscript p. 974.

---

### Definition (A.20 vector derivative)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.1 matrix transpose)

**Statement.**
Let $\boldsymbol{x}=\left(x_{1}, \ldots, x_{k}\right)^{\prime}$ be $k \times 1$ and $g(\boldsymbol{x})=g\left(x_{1}, \ldots, x_{k}\right): \mathbb{R}^{k} \rightarrow \mathbb{R}$. The vector derivative is

$$
\frac{\partial}{\partial \boldsymbol{x}} g(\boldsymbol{x})=\left(\begin{array}{c}
\frac{\partial}{\partial x_{1}} g(\boldsymbol{x}) \\
\vdots \\
\frac{\partial}{\partial x_{k}} g(\boldsymbol{x})
\end{array}\right)
$$

and

$$
\frac{\partial}{\partial \boldsymbol{x}^{\prime}} g(\boldsymbol{x})=\left(\begin{array}{lll}
\frac{\partial}{\partial x_{1}} g(\boldsymbol{x}) & \cdots & \frac{\partial}{\partial x_{k}} g(\boldsymbol{x})
\end{array}\right) .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\frac{\partial}{\partial\boldsymbol{x}}g(\boldsymbol{x})$ and $\frac{\partial}{\partial\boldsymbol{x}^{\prime}}g(\boldsymbol{x})$ at $\boldsymbol{x} \in \mathbb{R}^{k}$ requires $g : U \to \mathbb{R}$ to be defined on an open neighborhood $U \subseteq \mathbb{R}^{k}$ of $\boldsymbol{x}$ with all $k$ partial derivatives $\frac{\partial g}{\partial x_{j}}(\boldsymbol{x}) = \lim_{h \to 0}\frac{g(\boldsymbol{x} + h\boldsymbol{e}_{j}) - g(\boldsymbol{x})}{h}$ existing finitely in $\mathbb{R}$ (while multivariable chain/product rules additionally require total Fréchet differentiability $g(\boldsymbol{x} + \boldsymbol{h}) - g(\boldsymbol{x}) = (\frac{\partial}{\partial\boldsymbol{x}^{\prime}}g(\boldsymbol{x}))\boldsymbol{h} + o(\|\boldsymbol{h}\|)$ as $\boldsymbol{h} \to \boldsymbol{0}$, guaranteed when all partials are continuous near $\boldsymbol{x}$; cf. `hansen_2022_probabilitystatistics :: Definition A.14`). Layout conventions used in `Theorem A.6`: $\frac{\partial}{\partial\boldsymbol{x}}g(\boldsymbol{x}) \in \mathbb{R}^{k \times 1}$ is the column gradient, $\frac{\partial}{\partial\boldsymbol{x}^{\prime}}g(\boldsymbol{x}) = (\frac{\partial}{\partial\boldsymbol{x}}g(\boldsymbol{x}))^{\prime} \in \mathbb{R}^{1 \times k}$ is the row Jacobian $\mathrm{D}g(\boldsymbol{x})$ of Magnus and Neudecker (2019, Definition 9.1), for $\boldsymbol{f} : U \to \mathbb{R}^{m}$, $\frac{\partial}{\partial\boldsymbol{x}}(\boldsymbol{f}(\boldsymbol{x})^{\prime}) \in \mathbb{R}^{k \times m}$ has $(i, j)$ entry $\frac{\partial f_{j}}{\partial x_{i}}$ while $\frac{\partial}{\partial\boldsymbol{x}^{\prime}}\boldsymbol{f}(\boldsymbol{x}) = (\frac{\partial}{\partial\boldsymbol{x}}\boldsymbol{f}(\boldsymbol{x})^{\prime})^{\prime} \in \mathbb{R}^{m \times k}$ is the Jacobian $(\frac{\partial f_{i}}{\partial x_{j}})$, and for a scalar function $\phi : W \to \mathbb{R}$ on an open set $W \subseteq \mathbb{R}^{k \times r}$ of *unconstrained* matrices $\boldsymbol{A} = (a_{ij})$, $\frac{\partial}{\partial\boldsymbol{A}}\phi(\boldsymbol{A}) \in \mathbb{R}^{k \times r}$ denotes the matrix $(\frac{\partial\phi}{\partial a_{ij}})_{1 \le i \le k,\, 1 \le j \le r}$ (related to Magnus and Neudecker's vectorized derivative $\mathrm{D}\phi(\boldsymbol{A}) = \frac{\partial\phi(\boldsymbol{A})}{\partial(\operatorname{vec}\boldsymbol{A})^{\prime}}$ by $\mathrm{D}\phi(\boldsymbol{A}) = (\operatorname{vec}\frac{\partial\phi}{\partial\boldsymbol{A}})^{\prime}$).

**Note.** Section A.20 Matrix Calculus. Source passage: Appendix_A/Appendix_A.md, lines 921-937; manuscript p. 974.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Theorem A.6

**Depends on:** Definition (A.5 trace), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.8 determinant), Definition (A.8 minor cofactor and Laplace expansion), Theorem A.1, Definition (A.20 vector derivative), Result (A.5 trace of a matrix product)

**Regime.** Deterministic; conformable vectors x, a and matrices A, B (with A nonsingular and det(A) > 0 for log det(A) in part 6).

**Delivers.** Six vector and matrix derivative rules for linear forms, quadratic forms, tr(BA), and log det(A).

**Statement.**
**Theorem A.6** Properties of matrix derivatives

1. $\frac{\partial}{\partial \boldsymbol{x}}\left(\boldsymbol{a}^{\prime} \boldsymbol{x}\right)=\frac{\partial}{\partial \boldsymbol{x}}\left(\boldsymbol{x}^{\prime} \boldsymbol{a}\right)=\boldsymbol{a}$
2. $\frac{\partial}{\partial \boldsymbol{x}}\left(\boldsymbol{x}^{\prime} \boldsymbol{A}\right)=\boldsymbol{A}$ and $\frac{\partial}{\partial \boldsymbol{x}^{\prime}}(\boldsymbol{A} \boldsymbol{x})=\boldsymbol{A}$
3. $\frac{\partial}{\partial \boldsymbol{x}}\left(\boldsymbol{x}^{\prime} \boldsymbol{A} \boldsymbol{x}\right)=\left(\boldsymbol{A}+\boldsymbol{A}^{\prime}\right) \boldsymbol{x}$
4. $\frac{\partial^{2}}{\partial \boldsymbol{x} \partial \boldsymbol{x}^{\prime}}\left(\boldsymbol{x}^{\prime} \boldsymbol{A} \boldsymbol{x}\right)=\boldsymbol{A}+\boldsymbol{A}^{\prime}$
5. $\frac{\partial}{\partial \boldsymbol{A}} \operatorname{tr}(\boldsymbol{B} \boldsymbol{A})=\boldsymbol{B}^{\prime}$
6. $\frac{\partial}{\partial \boldsymbol{A}} \log \operatorname{det}(\boldsymbol{A})=\left(\boldsymbol{A}^{-}\right)^{\prime}$

**Proof.**
To show part 1, note that

$$
\frac{\partial}{\partial x_{j}}\left(\boldsymbol{a}^{\prime} \boldsymbol{x}\right)=\frac{\partial}{\partial x_{j}}\left(a_{1} x_{1}+\cdots+a_{k} x_{k}\right)=a_{j} .
$$

Thus

$$
\frac{\partial}{\partial \boldsymbol{x}}\left(\boldsymbol{a}^{\prime} \boldsymbol{x}\right)=\left(\begin{array}{c}
a_{1} \\
\vdots \\
a_{k}
\end{array}\right)=\boldsymbol{a}
$$

as claimed.

For part 2, write $\boldsymbol{A}=\left[\boldsymbol{a}_{1}, \ldots, \boldsymbol{a}_{m}\right]$ so that

$$
\frac{\partial}{\partial \boldsymbol{x}}\left(\boldsymbol{x}^{\prime} \boldsymbol{A}\right)=\frac{\partial}{\partial \boldsymbol{x}}\left[\boldsymbol{x}^{\prime} \boldsymbol{a}_{1}, \ldots, \boldsymbol{x}^{\prime} \boldsymbol{a}_{m}\right]=\left[\frac{\partial}{\partial \boldsymbol{x}}\left(\boldsymbol{x}^{\prime} \boldsymbol{a}_{1}\right), \ldots, \frac{\partial}{\partial \boldsymbol{x}}\left(\boldsymbol{x}^{\prime} \boldsymbol{a}_{m}\right)\right]=\left[\boldsymbol{a}_{1}, \ldots, \boldsymbol{a}_{m}\right]=\boldsymbol{A}
$$

using part 1. $\frac{\partial}{\partial \boldsymbol{x}^{\prime}}(\boldsymbol{A} \boldsymbol{x})=\boldsymbol{A}$ follows by taking the transpose.

For part 3, notice $\boldsymbol{x}^{\prime} \boldsymbol{A} \boldsymbol{x}=\boldsymbol{x}^{\prime} \boldsymbol{A}^{\prime} \boldsymbol{x}$ and apply the product rule and then part 2,

$$
\frac{\partial}{\partial \boldsymbol{x}}\left(\boldsymbol{x}^{\prime} \boldsymbol{A} \boldsymbol{x}\right)=\frac{\partial}{\partial \boldsymbol{x}}\left(\boldsymbol{x}^{\prime} \boldsymbol{I}_{k}\right) \boldsymbol{A} \boldsymbol{x}+\frac{\partial}{\partial \boldsymbol{x}}\left(\boldsymbol{x}^{\prime} \boldsymbol{A}^{\prime}\right) \boldsymbol{x}=\boldsymbol{I}_{k} \boldsymbol{A} \boldsymbol{x}+\boldsymbol{A}^{\prime} \boldsymbol{x}=\left(\boldsymbol{A}+\boldsymbol{A}^{\prime}\right) \boldsymbol{x} .
$$

For part 4, applying part 3 we find

$$
\frac{\partial^{2}}{\partial \boldsymbol{x} \partial \boldsymbol{x}^{\prime}}\left(\boldsymbol{x}^{\prime} \boldsymbol{A x}\right)=\frac{\partial}{\partial \boldsymbol{x}} \frac{\partial}{\partial \boldsymbol{x}^{\prime}}\left(\boldsymbol{x}^{\prime} \boldsymbol{A x}\right)=\frac{\partial}{\partial \boldsymbol{x}} \boldsymbol{x}^{\prime}\left(\boldsymbol{A}+\boldsymbol{A}^{\prime}\right)=\boldsymbol{A}+\boldsymbol{A}^{\prime} .
$$

For part 5, recall from Section A.5 that we can write out explicitly

$$
\operatorname{tr}(\boldsymbol{B} \boldsymbol{A})=\sum_{i} \sum_{j} a_{i j} b_{j i} .
$$

Thus if we take the derivative with respect to $a_{i j}$ we find

$$
\frac{\partial}{\partial a_{i j}} \operatorname{tr}(\boldsymbol{B} \boldsymbol{A})=b_{j i} .
$$

which is the $i j^{th}$ element of $\boldsymbol{B}^{\prime}$, establishing part 5.

For part 6, recall Laplace's expansion

$$
\operatorname{det} \boldsymbol{A}=\sum_{j=1}^{k} a_{i j} C_{i j} .
$$

where $C_{i j}$ is the $i j^{th}$ cofactor of $\boldsymbol{A}$. Set $\boldsymbol{C}=\left(C_{i j}\right)$. Observe that $C_{i j}$ for $j=1, \ldots, k$ are not functions of $a_{i j}$. Thus the derivative with respect to $a_{i j}$ is

$$
\frac{\partial}{\partial a_{i j}} \log \operatorname{det}(\boldsymbol{A})=(\operatorname{det} \boldsymbol{A})^{-1} \frac{\partial}{\partial a_{i j}} \operatorname{det} \boldsymbol{A}=(\operatorname{det} \boldsymbol{A})^{-1} C_{i j} .
$$

Together this implies

$$
\frac{\partial}{\partial \boldsymbol{A}} \log \operatorname{det}(\boldsymbol{A})=(\operatorname{det} \boldsymbol{A})^{-1} \boldsymbol{C}=\boldsymbol{A}^{-1}
$$

where the second equality is Theorem A.1.12.

**Note (printed slip).** Part 6 of the statement prints $(\boldsymbol{A}^{-})^{\prime}$ with the generalized-inverse superscript; read $(\boldsymbol{A}^{-1})^{\prime}$ for nonsingular $\boldsymbol{A}$ with $\operatorname{det}(\boldsymbol{A})>0$.

**Note (addendum).** In the proof of part 6, the final display writes $(\operatorname{det}\boldsymbol{A})^{-1}\boldsymbol{C}=\boldsymbol{A}^{-1}$ by invoking Theorem A.1.12. Because Theorem A.1.12 omits the transpose on the cofactor matrix $\boldsymbol{C}$, $(\operatorname{det}\boldsymbol{A})^{-1}\boldsymbol{C}$ actually equals $(\boldsymbol{A}^{-1})^{\prime}$, matching the transpose in part 6 once $\boldsymbol{A}^{-}$ is read as $\boldsymbol{A}^{-1}$.

**Note (addendum).** Mathematical completion (exact dimensions, $\log|\operatorname{det}\boldsymbol{A}|$ domain, and symmetric-matrix differentiation caveat): Exact conformability and open-domain hypotheses (Magnus and Neudecker (2019, Section 9.9), Magnus and Neudecker (2019, Section 9.10), and Magnus and Neudecker (2019, Theorem 8.2)): (1) $\boldsymbol{x}, \boldsymbol{a} \in \mathbb{R}^{k}$ ($\boldsymbol{a}$ constant); (2) $\boldsymbol{x} \in \mathbb{R}^{k}$ with constant $\boldsymbol{A} \in \mathbb{R}^{k \times m}$ in $\frac{\partial}{\partial\boldsymbol{x}}(\boldsymbol{x}^{\prime}\boldsymbol{A}) = \boldsymbol{A}$ and constant $\boldsymbol{A} \in \mathbb{R}^{m \times k}$ in $\frac{\partial}{\partial\boldsymbol{x}^{\prime}}(\boldsymbol{Ax}) = (\frac{\partial}{\partial\boldsymbol{x}}(\boldsymbol{x}^{\prime}\boldsymbol{A}^{\prime}))^{\prime} = (\boldsymbol{A}^{\prime})^{\prime} = \boldsymbol{A}$; (3 & 4) $\boldsymbol{x} \in \mathbb{R}^{k}$ and constant $\boldsymbol{A} \in \mathbb{R}^{k \times k}$, where entrywise $\frac{\partial}{\partial x_{\ell}}(\sum_{i,j=1}^{k} a_{ij}x_{i}x_{j}) = \sum_{j=1}^{k} a_{\ell j}x_{j} + \sum_{i=1}^{k} a_{i\ell}x_{i} = ((\boldsymbol{A} + \boldsymbol{A}^{\prime})\boldsymbol{x})_{\ell}$ (justifying the product-rule split in the printed proof) and $\frac{\partial^{2}}{\partial x_{\ell}\partial x_{m}}(\boldsymbol{x}^{\prime}\boldsymbol{Ax}) = a_{\ell m} + a_{m\ell}$ gives $\boldsymbol{A} + \boldsymbol{A}^{\prime}$ (reducing to $2\boldsymbol{Ax}$ and $2\boldsymbol{A}$ when $\boldsymbol{A} = \boldsymbol{A}^{\prime}$); (5) *unconstrained* $\boldsymbol{A} \in \mathbb{R}^{k \times r}$ and constant $\boldsymbol{B} \in \mathbb{R}^{r \times k}$ (equivalently $\frac{\partial}{\partial\boldsymbol{A}}\operatorname{tr}(\boldsymbol{AB}) = \boldsymbol{B}^{\prime}$ by `Result (A.5 trace of a matrix product)`); (6) *unconstrained* $\boldsymbol{A} \in \mathbb{R}^{k \times k}$ on the open set $\{\boldsymbol{A} \in \mathbb{R}^{k \times k} : \operatorname{det}(\boldsymbol{A}) > 0\}$ (continuous since $\operatorname{det}$ is a polynomial), where the corrected formula is $\frac{\partial}{\partial\boldsymbol{A}}\log\operatorname{det}(\boldsymbol{A}) = (\boldsymbol{A}^{-1})^{\prime}$ via $(\operatorname{det}\boldsymbol{A})^{-1}\boldsymbol{C} = ((\operatorname{det}\boldsymbol{A})^{-1}\boldsymbol{C}^{\prime})^{\prime} = (\boldsymbol{A}^{-1})^{\prime}$ (see printed-slip notes and addenda); more generally, on the full open set $\{\boldsymbol{A} \in \mathbb{R}^{k \times k} : \operatorname{det}(\boldsymbol{A}) \ne 0\}$, $\frac{\partial}{\partial\boldsymbol{A}}\log|\operatorname{det}(\boldsymbol{A})| = (\boldsymbol{A}^{-1})^{\prime}$ holds on both connected components $\operatorname{det}\boldsymbol{A} > 0$ and $\operatorname{det}\boldsymbol{A} < 0$ since $\frac{\partial}{\partial a_{ij}}\log(-\operatorname{det}\boldsymbol{A}) = (-\operatorname{det}\boldsymbol{A})^{-1}(-C_{ij}) = (\operatorname{det}\boldsymbol{A})^{-1}C_{ij}$. **Symmetric-argument caveat** (Magnus and Neudecker (2019, Section 15.4)): Parts 5 and 6 treat all entries $a_{ij}$ of $\boldsymbol{A}$ as independent variables; if $\boldsymbol{A} = \boldsymbol{A}^{\prime} \in \mathbb{R}^{k \times k}$ is *constrained to be symmetric* ($a_{ji} \equiv a_{ij}$, $k(k+1)/2$ free variables in $\operatorname{vech}(\boldsymbol{A})$ with $\operatorname{vec}(\boldsymbol{A}) = \boldsymbol{D}_{k}\operatorname{vech}(\boldsymbol{A})$), chain-rule differentiation with respect to the distinct free coordinates $a_{ij}$ ($i \le j$) doubles off-diagonal derivatives: $\frac{\partial}{\partial a_{ii}}\operatorname{tr}(\boldsymbol{BA}) = b_{ii}$ and $\frac{\partial}{\partial a_{ij}}\operatorname{tr}(\boldsymbol{BA}) = b_{ji} + b_{ij}$ for $i < j$ (i.e., $\boldsymbol{B} + \boldsymbol{B}^{\prime} - \operatorname{diag}(b_{11}, \dots, b_{kk})$), and $\frac{\partial}{\partial a_{ii}}\log|\operatorname{det}(\boldsymbol{A})| = (\boldsymbol{A}^{-1})_{ii}$ while $\frac{\partial}{\partial a_{ij}}\log|\operatorname{det}(\boldsymbol{A})| = 2(\boldsymbol{A}^{-1})_{ij}$ for $i < j$ (i.e., $2\boldsymbol{A}^{-1} - \operatorname{diag}((\boldsymbol{A}^{-1})_{11}, \dots, (\boldsymbol{A}^{-1})_{kk})$, or in differential form $\mathrm{d}\log|\operatorname{det}(\boldsymbol{A})| = \operatorname{tr}(\boldsymbol{A}^{-1}\mathrm{d}\boldsymbol{A}) = (\mathrm{d}\operatorname{vech}\boldsymbol{A})^{\prime}\boldsymbol{D}_{k}^{\prime}\operatorname{vec}(\boldsymbol{A}^{-1})$).

**Note.** The element-by-element derivations of parts 1 through 6 ('To show part 1, note that ...' through 'where the second equality is Theorem A.1.12.') immediately follow the theorem statement. Section A.20 Matrix Calculus. Source passage: Appendix_A/Appendix_A.md, lines 941-948; proof lines 950-1020; manuscript p. 974-975.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1796-L1882)

---

### Definition (A.21 vec operator)

**Depends on:** Definition (A.1 scalars vectors and matrices)

**Statement.**
Let $\boldsymbol{A}=\left[\boldsymbol{a}_{1} \quad \boldsymbol{a}_{2} \quad \cdots \quad \boldsymbol{a}_{n}\right]$ be $m \times n$. The **vec** of $\boldsymbol{A}$, denoted by $\operatorname{vec}(\boldsymbol{A})$, is the $m n \times 1$ vector

$$
\operatorname{vec}(\boldsymbol{A})=\left(\begin{array}{c}
\boldsymbol{a}_{1} \\
\boldsymbol{a}_{2} \\
\vdots \\
\boldsymbol{a}_{n}
\end{array}\right) .
$$

**Note (addendum).** Mathematical completion: For fixed dimensions $(m, n)$, $\operatorname{vec} : \mathbb{R}^{m \times n} \to \mathbb{R}^{mn}$ is a linear vector-space isomorphism (`Matrix.vec` in `Mathlib`) with explicit coordinate index $(\operatorname{vec}\boldsymbol{A})_{(j-1)m+i} = a_{ij}$ ($1 \le i \le m, 1 \le j \le n$) and Euclidean inner-product identity $(\operatorname{vec}\boldsymbol{A})^{\prime}\operatorname{vec}\boldsymbol{B} = \sum_{j=1}^{n}\sum_{i=1}^{m} a_{ij}b_{ij} = \operatorname{tr}(\boldsymbol{A}^{\prime}\boldsymbol{B})$ for $\boldsymbol{A}, \boldsymbol{B} \in \mathbb{R}^{m \times n}$ (Magnus and Neudecker (2019, Section 2.4)). Note that $\operatorname{vec}(\boldsymbol{A}) = \operatorname{vec}(\boldsymbol{B})$ implies $\boldsymbol{A} = \boldsymbol{B}$ only when $\boldsymbol{A}$ and $\boldsymbol{B}$ have the same dimensions (for instance, $\operatorname{vec}(\boldsymbol{a}^{\prime}) = \operatorname{vec}(\boldsymbol{a}) = \boldsymbol{a}$ for any column vector $\boldsymbol{a} \in \mathbb{R}^{m}$, although $\boldsymbol{a}^{\prime}$ is $1 \times m$ and $\boldsymbol{a}$ is $m \times 1$).

**Note.** Section A.21 Kronecker Products and the Vec Operator. Source passage: Appendix_A/Appendix_A.md, lines 1024-1033; manuscript p. 976.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Definition (A.21 Kronecker product)

**Depends on:** Definition (A.1 partitioned matrix), Definition (A.4 scalar product vector inner product and orthogonality)

**Statement.**
Let $\boldsymbol{A}=\left(a_{i j}\right)$ be an $m \times n$ matrix and let $\boldsymbol{B}$ be any matrix. The **Kronecker product** of $\boldsymbol{A}$ and $\boldsymbol{B}$, denoted $\boldsymbol{A} \otimes \boldsymbol{B}$, is the matrix

$$
\boldsymbol{A} \otimes \boldsymbol{B}=\left[\begin{array}{cccc}
a_{11} \boldsymbol{B} & a_{12} \boldsymbol{B} & \cdots & a_{1 n} \boldsymbol{B} \\
a_{21} \boldsymbol{B} & a_{22} \boldsymbol{B} & \cdots & a_{2 n} \boldsymbol{B} \\
\vdots & \vdots & & \vdots \\
a_{m 1} \boldsymbol{B} & a_{m 2} \boldsymbol{B} & \cdots & a_{m n} \boldsymbol{B}
\end{array}\right] .
$$

**Note (addendum).** Mathematical completion: Unlike ordinary matrix multiplication, $\boldsymbol{A} \otimes \boldsymbol{B}$ (`Matrix.kroneckerMap (*)` in `Mathlib`; Magnus and Neudecker (2019, Section 2.2) and Horn and Johnson (1991, Definition 4.2.1)) is defined for **all** matrix dimensions $\boldsymbol{A} = (a_{ij}) \in \mathbb{R}^{m \times n}$ and $\boldsymbol{B} = (b_{rs}) \in \mathbb{R}^{p \times q}$ without conformability restrictions, producing an $(mp) \times (nq)$ matrix with scalar entry $(\boldsymbol{A} \otimes \boldsymbol{B})_{(i-1)p+r,\,(j-1)q+s} = a_{ij}b_{rs}$ ($1 \le i \le m, 1 \le j \le n, 1 \le r \le p, 1 \le s \le q$). It is bilinear in both arguments (so $\boldsymbol{A} \otimes (\boldsymbol{B} + \boldsymbol{C}) = \boldsymbol{A} \otimes \boldsymbol{B} + \boldsymbol{A} \otimes \boldsymbol{C}$ and $(c\boldsymbol{A}) \otimes \boldsymbol{B} = \boldsymbol{A} \otimes (c\boldsymbol{B}) = c(\boldsymbol{A} \otimes \boldsymbol{B})$) and non-commutative in general ($\boldsymbol{A} \otimes \boldsymbol{B} \ne \boldsymbol{B} \otimes \boldsymbol{A}$, though they are permutation-equivalent via commutation matrices; Horn and Johnson (1991, Corollary 4.3.10)).

**Note.** Section A.21 Kronecker Products and the Vec Operator. Source passage: Appendix_A/Appendix_A.md, lines 1035-1044; manuscript p. 976.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (1991). Topics in Matrix Analysis. Cambridge University Press. · [DOI 10.1017/CBO9780511840371](https://doi.org/10.1017/CBO9780511840371) · ISBN 0-521-30587-X (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Theorem A.7

**Depends on:** Definition (A.3 matrix addition), Definition (A.4 matrix multiplication), Definition (A.5 trace), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.8 determinant), Definition (A.10 positive semi-definite and positive definite matrices), Definition (A.21 vec operator), Definition (A.21 Kronecker product)

**Regime.** Deterministic; conformable matrices (square in part 5 and part 6, nonsingular in part 7, positive definite in part 8).

**Delivers.** Ten algebraic identities for Kronecker products and the vec operator, including mixed-product, transpose, trace, determinant, inverse, positive definiteness, and vec(ABC) formulas.

**Statement.**
**Theorem A.7** Properties of the Kronecker product

1. $(\boldsymbol{A}+\boldsymbol{B}) \otimes \boldsymbol{C}=\boldsymbol{A} \otimes \boldsymbol{C}+\boldsymbol{B} \otimes \boldsymbol{C}$
2. $(\boldsymbol{A} \otimes \boldsymbol{B})(\boldsymbol{C} \otimes \boldsymbol{D})=\boldsymbol{A} \boldsymbol{C} \otimes \boldsymbol{B} \boldsymbol{D}$
3. $\boldsymbol{A} \otimes(\boldsymbol{B} \otimes \boldsymbol{C})=(\boldsymbol{A} \otimes \boldsymbol{B}) \otimes C$
4. $(\boldsymbol{A} \otimes \boldsymbol{B})^{\prime}=\boldsymbol{A}^{\prime} \otimes \boldsymbol{B}^{\prime}$
5. $\operatorname{tr}(\boldsymbol{A} \otimes \boldsymbol{B})=\operatorname{tr}(\boldsymbol{A}) \operatorname{tr}(\boldsymbol{B})$
6. If $\boldsymbol{A}$ is $m \times m$ and $\boldsymbol{B}$ is $n \times n, \operatorname{det}(\boldsymbol{A} \otimes \boldsymbol{B})=(\operatorname{det}(\boldsymbol{A}))^{n}(\operatorname{det}(\boldsymbol{B}))^{m}$
7. $(\boldsymbol{A} \otimes \boldsymbol{B})^{-1}=\boldsymbol{A}^{-1} \otimes \boldsymbol{B}^{-1}$
8. If $\boldsymbol{A}>0$ and $\boldsymbol{B}>0$ then $\boldsymbol{A} \otimes \boldsymbol{B}>0$
9. $\operatorname{vec}(\boldsymbol{A B C})=\left(\boldsymbol{C}^{\prime} \otimes \boldsymbol{A}\right) \operatorname{vec}(\boldsymbol{B})$
10. $\operatorname{tr}(\boldsymbol{A B C D})=\operatorname{vec}\left(\boldsymbol{D}^{\prime}\right)^{\prime}\left(\boldsymbol{C}^{\prime} \otimes \boldsymbol{A}\right) \operatorname{vec}(\boldsymbol{B})$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (exact dimension/invertibility hypotheses and omitted proofs of all 10 Kronecker/`vec` properties): Exact dimensions (Magnus and Neudecker (2019, Section 2.2), Magnus and Neudecker (2019, Section 2.3), Magnus and Neudecker (2019, Theorem 2.2), Magnus and Neudecker (2019, Theorem 2.3), and Horn and Johnson (1991, Section 4.2)): (1) $\boldsymbol{A}, \boldsymbol{B} \in \mathbb{R}^{m \times n}$, $\boldsymbol{C} \in \mathbb{R}^{p \times q}$: block $(i, j)$ is $(a_{ij} + b_{ij})\boldsymbol{C} = a_{ij}\boldsymbol{C} + b_{ij}\boldsymbol{C}$. (2) Conformable $\boldsymbol{A} \in \mathbb{R}^{m \times n}, \boldsymbol{C} \in \mathbb{R}^{n \times r}, \boldsymbol{B} \in \mathbb{R}^{p \times q}, \boldsymbol{D} \in \mathbb{R}^{q \times s}$: by `Definition (A.4 partitioned matrix multiplication)`, the $(i, \ell)$ $p \times s$ block of $(\boldsymbol{A} \otimes \boldsymbol{B})(\boldsymbol{C} \otimes \boldsymbol{D})$ is $\sum_{j=1}^{n}(a_{ij}\boldsymbol{B})(c_{j\ell}\boldsymbol{D}) = (\sum_{j=1}^{n} a_{ij}c_{j\ell})\boldsymbol{BD} = (\boldsymbol{AC})_{i\ell}\boldsymbol{BD}$, matching $\boldsymbol{AC} \otimes \boldsymbol{BD}$. (3) Arbitrary $\boldsymbol{A} \in \mathbb{R}^{m \times n}, \boldsymbol{B} \in \mathbb{R}^{p \times q}, \boldsymbol{C} \in \mathbb{R}^{r \times s}$: both $(mpr) \times (nqs)$ matrices have entry $a_{ij}b_{uv}c_{\alpha\beta}$ at composite row $(i, u, \alpha)$ and column $(j, v, \beta)$. (4) Arbitrary $\boldsymbol{A} \in \mathbb{R}^{m \times n}, \boldsymbol{B} \in \mathbb{R}^{p \times q}$: block $(j, i)$ of $(\boldsymbol{A} \otimes \boldsymbol{B})^{\prime}$ is $(a_{ij}\boldsymbol{B})^{\prime} = a_{ij}\boldsymbol{B}^{\prime}$, matching $\boldsymbol{A}^{\prime} \otimes \boldsymbol{B}^{\prime}$. (5) Square $\boldsymbol{A} \in \mathbb{R}^{m \times m}, \boldsymbol{B} \in \mathbb{R}^{n \times n}$: $\operatorname{tr}(\boldsymbol{A} \otimes \boldsymbol{B}) = \sum_{i=1}^{m}\operatorname{tr}(a_{ii}\boldsymbol{B}) = (\sum_{i=1}^{m} a_{ii})\operatorname{tr}(\boldsymbol{B}) = \operatorname{tr}(\boldsymbol{A})\operatorname{tr}(\boldsymbol{B})$. (6) Square $\boldsymbol{A} \in \mathbb{R}^{m \times m}, \boldsymbol{B} \in \mathbb{R}^{n \times n}$ (`Matrix.det_kronecker` in `Mathlib`; Magnus and Neudecker (2019, Corollary 2.2)): by (2), $\boldsymbol{A} \otimes \boldsymbol{B} = (\boldsymbol{A} \otimes \boldsymbol{I}_{n})(\boldsymbol{I}_{m} \otimes \boldsymbol{B})$. Here $\boldsymbol{I}_{m} \otimes \boldsymbol{B} = \operatorname{diag}(\boldsymbol{B}, \dots, \boldsymbol{B})$ ($m$ diagonal blocks) has determinant $(\operatorname{det}\boldsymbol{B})^{m}$ by repeated item 6 of `Theorem A.1`, while letting $\boldsymbol{K}_{m,n} \in \mathbb{R}^{mn \times mn}$ be the commutation permutation matrix swapping composite indices $(i, r) \mapsto (r, i)$ ($\boldsymbol{K}_{m,n}^{\prime}\boldsymbol{K}_{m,n} = \boldsymbol{I}_{mn}$) gives $\boldsymbol{K}_{m,n}^{\prime}(\boldsymbol{A} \otimes \boldsymbol{I}_{n})\boldsymbol{K}_{m,n} = \boldsymbol{I}_{n} \otimes \boldsymbol{A} = \operatorname{diag}(\boldsymbol{A}, \dots, \boldsymbol{A})$ ($n$ blocks), so items 3, 4, and 6 of `Theorem A.1` yield $\operatorname{det}(\boldsymbol{A} \otimes \boldsymbol{I}_{n}) = (\operatorname{det}\boldsymbol{A})^{n}$ and $\operatorname{det}(\boldsymbol{A} \otimes \boldsymbol{B}) = (\operatorname{det}\boldsymbol{A})^{n}(\operatorname{det}\boldsymbol{B})^{m}$. (7) Nonsingular $\boldsymbol{A} \in \mathbb{R}^{m \times m}, \boldsymbol{B} \in \mathbb{R}^{n \times n}$: by (2), $(\boldsymbol{A} \otimes \boldsymbol{B})(\boldsymbol{A}^{-1} \otimes \boldsymbol{B}^{-1}) = \boldsymbol{I}_{m} \otimes \boldsymbol{I}_{n} = \boldsymbol{I}_{mn} = (\boldsymbol{A}^{-1} \otimes \boldsymbol{B}^{-1})(\boldsymbol{A} \otimes \boldsymbol{B})$ (and by (6), $\boldsymbol{A} \otimes \boldsymbol{B}$ is nonsingular iff both $\boldsymbol{A}$ and $\boldsymbol{B}$ are nonsingular). (8) Symmetric $\boldsymbol{A} > 0$ ($\mathbb{R}^{m \times m}$) and $\boldsymbol{B} > 0$ ($\mathbb{R}^{n \times n}$): `Theorem A.3` and `Theorem A.4` give $\boldsymbol{A} = \boldsymbol{H}_{A}\boldsymbol{\Lambda}_{A}\boldsymbol{H}_{A}^{\prime}$ ($\lambda_{i} > 0$) and $\boldsymbol{B} = \boldsymbol{H}_{B}\boldsymbol{\Lambda}_{B}\boldsymbol{H}_{B}^{\prime}$ ($\mu_{j} > 0$); by (2) and (4), $\boldsymbol{A} \otimes \boldsymbol{B}$ is symmetric and equals $(\boldsymbol{H}_{A} \otimes \boldsymbol{H}_{B})(\boldsymbol{\Lambda}_{A} \otimes \boldsymbol{\Lambda}_{B})(\boldsymbol{H}_{A} \otimes \boldsymbol{H}_{B})^{\prime}$ with orthogonal $\boldsymbol{H}_{A} \otimes \boldsymbol{H}_{B}$ and diagonal entries $\lambda_{i}\mu_{j} > 0$, so $\boldsymbol{A} \otimes \boldsymbol{B} > 0$ by `Theorem A.4` item 4 (similarly $\boldsymbol{A} \ge 0, \boldsymbol{B} \ge 0 \implies \boldsymbol{A} \otimes \boldsymbol{B} \ge 0$, and $\operatorname{rank}(\boldsymbol{A} \otimes \boldsymbol{B}) = \operatorname{rank}(\boldsymbol{A})\operatorname{rank}(\boldsymbol{B})$; Magnus and Neudecker (2019, Corollary 2.3)). (9) Conformable $\boldsymbol{A} \in \mathbb{R}^{m \times n}, \boldsymbol{B} \in \mathbb{R}^{n \times p}, \boldsymbol{C} \in \mathbb{R}^{p \times q}$ (Roth (1934)): for any $\boldsymbol{u} \in \mathbb{R}^{m}, \boldsymbol{v} \in \mathbb{R}^{q}$, column $\ell$ of $\boldsymbol{uv}^{\prime}$ is $v_{\ell}\boldsymbol{u}$, so $\operatorname{vec}(\boldsymbol{uv}^{\prime}) = \boldsymbol{v} \otimes \boldsymbol{u}$; decomposing $\boldsymbol{B} = \sum_{j=1}^{p} \boldsymbol{b}_{j}\boldsymbol{e}_{j}^{\prime}$ ($\boldsymbol{b}_{j}$ column $j$ of $\boldsymbol{B}$) and using (2) gives $\operatorname{vec}(\boldsymbol{ABC}) = \sum_{j=1}^{p}\operatorname{vec}((\boldsymbol{Ab}_{j})(\boldsymbol{C}^{\prime}\boldsymbol{e}_{j})^{\prime}) = \sum_{j=1}^{p}((\boldsymbol{C}^{\prime}\boldsymbol{e}_{j}) \otimes (\boldsymbol{Ab}_{j})) = (\boldsymbol{C}^{\prime} \otimes \boldsymbol{A})\sum_{j=1}^{p}(\boldsymbol{e}_{j} \otimes \boldsymbol{b}_{j}) = (\boldsymbol{C}^{\prime} \otimes \boldsymbol{A})\sum_{j=1}^{p}\operatorname{vec}(\boldsymbol{b}_{j}\boldsymbol{e}_{j}^{\prime}) = (\boldsymbol{C}^{\prime} \otimes \boldsymbol{A})\operatorname{vec}(\boldsymbol{B})$. (10) Conformable $\boldsymbol{A} \in \mathbb{R}^{m \times n}, \boldsymbol{B} \in \mathbb{R}^{n \times p}, \boldsymbol{C} \in \mathbb{R}^{p \times q}, \boldsymbol{D} \in \mathbb{R}^{q \times m}$ (so $\boldsymbol{ABCD} \in \mathbb{R}^{m \times m}$ is square): using `Result (A.5 trace of a matrix product)`, $(\operatorname{vec}\boldsymbol{X})^{\prime}\operatorname{vec}\boldsymbol{Y} = \operatorname{tr}(\boldsymbol{X}^{\prime}\boldsymbol{Y})$ (`Definition (A.21 vec operator)`), and (9), $\operatorname{tr}(\boldsymbol{ABCD}) = \operatorname{tr}(\boldsymbol{D}(\boldsymbol{ABC})) = \operatorname{vec}(\boldsymbol{D}^{\prime})^{\prime}\operatorname{vec}(\boldsymbol{ABC}) = \operatorname{vec}(\boldsymbol{D}^{\prime})^{\prime}(\boldsymbol{C}^{\prime} \otimes \boldsymbol{A})\operatorname{vec}(\boldsymbol{B})$.

**Note.** The preceding sentence states the standing hypothesis that all matrix multiplications in the listed identities are conformable. Section A.21 Kronecker Products and the Vec Operator. Source passage: Appendix_A/Appendix_A.md, lines 1048-1059; manuscript p. 976.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (1991). Topics in Matrix Analysis. Cambridge University Press. · [DOI 10.1017/CBO9780511840371](https://doi.org/10.1017/CBO9780511840371) · ISBN 0-521-30587-X (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Roth, William E. (1934): “On direct product matrices,” *Bulletin of the American Mathematical Society*, 40, 461-468. · [DOI 10.1090/s0002-9904-1934-05899-3](https://doi.org/10.1090/s0002-9904-1934-05899-3)

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3180-L3219). Also: [`theorem_A_7_isUnit_iff_posSemidef`](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3221-L3233)

---

### Definition (A.22 vector norm and seminorm)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.2 complex vectors matrices and conjugate transpose), Definition (A.3 matrix addition), Definition (A.4 scalar product vector inner product and orthogonality)

**Statement.**
Given a vector space $V$ (such as Euclidean space $\mathbb{R}^{m}$ ) a **norm** is a function $\rho: V \rightarrow \mathbb{R}$ with the properties

1. $\rho(c \boldsymbol{a})=|c| \rho(\boldsymbol{a})$ for any complex number $c$ and $\boldsymbol{a} \in V$
2. $\rho(\boldsymbol{a}+\boldsymbol{b}) \leq \rho(\boldsymbol{a})+\rho(\boldsymbol{b})$
3. If $\rho(\boldsymbol{a})=0$ then $\boldsymbol{a}=0$.

A seminorm on $V$ is a function which satisfies the first two properties. The second property is known as the triangle inequality. It is the one property which typically needs a careful demonstration (as the other two properties typically hold by inspection).

**Note (addendum).** Mathematical completion: Two structural remarks (`Seminorm` and `NormedAddCommGroup` in `Mathlib`; Horn and Johnson (2012, Definition 5.1.1)): (1) *Scalar field*: When $V$ is a *real* vector space (such as $\mathbb{R}^{m}$, where $c\boldsymbol{a}$ is defined only for $c \in \mathbb{R}$), property 1 quantifies over $c \in \mathbb{R}$, whereas on a complex vector space (such as $\mathbb{C}^{m}$) it quantifies over $c \in \mathbb{C}$. (2) *Automatic non-negativity and $\rho(\boldsymbol{0}) = 0$*: Every seminorm automatically satisfies $\rho(\boldsymbol{0}) = 0$ and $\rho(\boldsymbol{a}) \ge 0$ for all $\boldsymbol{a} \in V$: setting $c = 0$ in property 1 gives $\rho(\boldsymbol{0}) = \rho(0\cdot\boldsymbol{a}) = |0|\rho(\boldsymbol{a}) = 0$, and combining properties 2 and 1 ($c = -1$) gives $0 = \rho(\boldsymbol{0}) = \rho(\boldsymbol{a} + (-\boldsymbol{a})) \le \rho(\boldsymbol{a}) + \rho(-\boldsymbol{a}) = 2\rho(\boldsymbol{a})$, forcing $\rho(\boldsymbol{a}) \ge 0$ (together with the reverse triangle inequality $|\rho(\boldsymbol{a}) - \rho(\boldsymbol{b})| \le \rho(\boldsymbol{a} - \boldsymbol{b})$ and, for norms, the equivalence $\rho(\boldsymbol{a}) = 0 \iff \boldsymbol{a} = \boldsymbol{0}$).

**Note.** Section A.22 Vector Norms. Source passage: Appendix_A/Appendix_A.md, lines 1063-1069; manuscript p. 976-977.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm)

**Depends on:** Definition (A.4 scalar product vector inner product and orthogonality), Definition (A.22 vector norm and seminorm)

**Statement.**
The typical norm used for Euclidean space $\mathbb{R}^{m}$ is the **Euclidean norm**

$$
\|\boldsymbol{a}\|=\left(\boldsymbol{a}^{\prime} \boldsymbol{a}\right)^{1 / 2}=\left(\sum_{i=1}^{m} a_{i}^{2}\right)^{1 / 2} .
$$

An alternative norm is the $p$-norm (for $p \geq 1$ )

$$
\|\boldsymbol{a}\|_{p}=\left(\sum_{i=1}^{m}\left|a_{i}\right|^{p}\right)^{1 / p} .
$$

Special cases include the Euclidean norm $(p=2)$, the 1-norm

$$
\|\boldsymbol{a}\|_{1}=\sum_{i=1}^{m}\left|a_{i}\right|
$$

and the sup-norm

$$
\|\boldsymbol{a}\|_{\infty}=\max \left(\left|a_{1}\right|, \ldots,\left|a_{m}\right|\right) .
$$

For real numbers $(m=1)$ these norms coincide.

**Note (addendum).** Mathematical completion: Verification that $\|\cdot\|_{p}$ ($1 \le p < \infty$) and $\|\cdot\|_{\infty}$ satisfy all three axioms of `Definition (A.22 vector norm and seminorm)` on $\mathbb{R}^{m}$ ($m \ge 1$; on $\mathbb{C}^{m}$, write the Euclidean norm as $(\boldsymbol{a}^{*}\boldsymbol{a})^{1/2} = (\sum_{i=1}^{m}|a_{i}|^{2})^{1/2}$ rather than $(\boldsymbol{a}^{\prime}\boldsymbol{a})^{1/2}$; Horn and Johnson (2012, Eq. (5.2.4))): homogeneity $\|c\boldsymbol{a}\|_{p} = (\sum_{i=1}^{m}|c|^{p}|a_{i}|^{p})^{1/p} = |c|\,\|\boldsymbol{a}\|_{p}$ (and $\|c\boldsymbol{a}\|_{\infty} = |c|\,\|\boldsymbol{a}\|_{\infty}$) and definiteness $\|\boldsymbol{a}\|_{p} = 0 \iff |a_{i}| = 0\;\forall i \iff \boldsymbol{a} = \boldsymbol{0}$ hold directly, while the triangle inequality $\|\boldsymbol{a} + \boldsymbol{b}\|_{p} \le \|\boldsymbol{a}\|_{p} + \|\boldsymbol{b}\|_{p}$ is Minkowski's inequality (`Result (Minkowski's Inequality B.13)`) for $1 \le p < \infty$ and $\max_{i}|a_{i} + b_{i}| \le \max_{i}(|a_{i}| + |b_{i}|) \le \|\boldsymbol{a}\|_{\infty} + \|\boldsymbol{b}\|_{\infty}$ for $p = \infty$ (moreover, $\|\boldsymbol{a}\|_{\infty} \le \|\boldsymbol{a}\|_{p} \le m^{1/p}\|\boldsymbol{a}\|_{\infty}$ yields $\lim_{p \to \infty}\|\boldsymbol{a}\|_{p} = \|\boldsymbol{a}\|_{\infty}$). The condition $p \ge 1$ is essential: for $0 < p < 1$, $\|\cdot\|_{p}$ violates the triangle inequality when $m \ge 2$ (e.g., $\|(1, 0)^{\prime} + (0, 1)^{\prime}\|_{1/2} = 4 > 2 = \|(1, 0)^{\prime}\|_{1/2} + \|(0, 1)^{\prime}\|_{1/2}$).

**Note.** Section A.22 Vector Norms. Source passage: Appendix_A/Appendix_A.md, lines 1071-1095; manuscript p. 977.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (A.23 Frobenius norm)

**Depends on:** Definition (A.5 trace), Definition (A.21 vec operator), Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm)

**Statement.**
Two common norms used for matrix spaces are the **Frobenius norm** and the **spectral norm**. We will use $\|\boldsymbol{A}\|_{F}$ for the Frobenius and $\|\boldsymbol{A}\|$ for the spectral norm. The spectral norm is more widely used.

The **Frobenius norm** of an $m \times k$ matrix $\boldsymbol{A}$ is the Euclidean norm applied to its elements

$$
\|\boldsymbol{A}\|_{F}=\|\operatorname{vec}(\boldsymbol{A})\|=\left(\operatorname{tr}\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)\right)^{1 / 2}=\left(\sum_{i=1}^{m} \sum_{j=1}^{k} a_{i j}^{2}\right)^{1 / 2} .
$$

**Note (addendum).** Mathematical completion: For $\boldsymbol{A} = (a_{ij}) \in \mathbb{R}^{m \times k}$ ($m, k \ge 1$; over $\mathbb{C}^{m \times k}$, replace $\boldsymbol{A}^{\prime}\boldsymbol{A}$ by $\boldsymbol{A}^{*}\boldsymbol{A}$ and $a_{ij}^{2}$ by $|a_{ij}|^{2}$), the $j$-th diagonal entry of $\boldsymbol{A}^{\prime}\boldsymbol{A}$ is $\sum_{i=1}^{m} a_{ij}^{2}$, so $\operatorname{tr}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \sum_{j=1}^{k}\sum_{i=1}^{m} a_{ij}^{2} = \|\operatorname{vec}(\boldsymbol{A})\|^{2}$, confirming all three equalities in the display (`Matrix.frobenius_norm_def` in `Mathlib`; Horn and Johnson (2012, Section 5.6)). Because $\operatorname{vec} : \mathbb{R}^{m \times k} \to \mathbb{R}^{mk}$ is a linear isomorphism (`Definition (A.21 vec operator)`), $\|\cdot\|_{F}$ inherits all three norm axioms of `Definition (A.22 vector norm and seminorm)` directly from the Euclidean vector norm on $\mathbb{R}^{mk}$, is invariant under two-sided orthogonal multiplication ($\|\boldsymbol{UAV}^{\prime}\|_{F} = \|\boldsymbol{A}\|_{F}$ for $\boldsymbol{U}^{\prime}\boldsymbol{U} = \boldsymbol{I}_{m}, \boldsymbol{V}^{\prime}\boldsymbol{V} = \boldsymbol{I}_{k}$), and is sub-multiplicative ($\|\boldsymbol{AB}\|_{F} \le \|\boldsymbol{A}\|_{F}\|\boldsymbol{B}\|_{F}$; `Result (Schwarz Matrix Inequality B.15)`), although it is *not* an induced matrix norm whenever $\min(m, k) \ge 2$ since $\|\boldsymbol{I}_{k}\|_{F} = \sqrt{k} \ne 1$.

**Note.** Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1099-1105; manuscript p. 977.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.23 Frobenius norm of a symmetric matrix)

**Depends on:** Definition (A.5 trace), Result (A.5 trace of a matrix product), Theorem A.3, Definition (A.23 Frobenius norm)

**Regime.** Deterministic; m x m real symmetric matrix A with eigenvalues lambda_1, ..., lambda_m.

**Delivers.** Eigenvalue representation ||A||_F = (sum_{ell=1}^m lambda_ell^2)^{1/2} in (A.16).

**Statement.**
When $m \times m \boldsymbol{A}$ is real symmetric then

$$
\|\boldsymbol{A}\|_{F}=\left(\sum_{\ell=1}^{m} \lambda_{\ell}^{2}\right)^{1 / 2}
$$

where $\lambda_{\ell}, \ell=1, \ldots, m$ are the eigenvalues of $\boldsymbol{A}$.

**Proof.**
To see this, by the spectral decomposition $\boldsymbol{A}=\boldsymbol{H} \boldsymbol{\Lambda} \boldsymbol{H}^{\prime}$ with $\boldsymbol{H}^{\prime} \boldsymbol{H}=\boldsymbol{I}$ and $\boldsymbol{\Lambda}=\operatorname{diag}\left\{\lambda_{1}, \ldots, \lambda_{m}\right\}$, so

$$
\|\boldsymbol{A}\|_{F}=\left(\operatorname{tr}\left(\boldsymbol{H} \boldsymbol{\Lambda} \boldsymbol{H}^{\prime} \boldsymbol{H} \boldsymbol{\Lambda} \boldsymbol{H}^{\prime}\right)\right)^{1 / 2}=(\operatorname{tr}(\boldsymbol{\Lambda} \boldsymbol{\Lambda}))^{1 / 2}=\left(\sum_{\ell=1}^{m} \lambda_{\ell}^{2}\right)^{1 / 2} . \tag{A.16}
$$

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ and $\boldsymbol{A} = \boldsymbol{A}^{\prime} \in \mathbb{R}^{m \times m}$. In the printed derivation (A.16), the first step uses symmetry $\boldsymbol{A}^{\prime}\boldsymbol{A} = \boldsymbol{A}^{2} = (\boldsymbol{H\Lambda H}^{\prime})(\boldsymbol{H\Lambda H}^{\prime})$ (`Theorem A.3`), the second step uses $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{m}$ together with cyclic trace invariance (`Result (A.5 trace of a matrix product)`): $\operatorname{tr}(\boldsymbol{H\Lambda}^{2}\boldsymbol{H}^{\prime}) = \operatorname{tr}(\boldsymbol{H}^{\prime}\boldsymbol{H\Lambda}^{2}) = \operatorname{tr}(\boldsymbol{\Lambda}^{2})$, and $\operatorname{tr}(\boldsymbol{\Lambda}^{2}) = \sum_{\ell=1}^{m} \lambda_{\ell}^{2}$. Symmetry (more generally normality $\boldsymbol{A}^{*}\boldsymbol{A} = \boldsymbol{AA}^{*}$ with $|\lambda_{\ell}|^{2}$; Horn and Johnson (2012, Theorem 2.5.3)) cannot be dropped: for non-symmetric $\boldsymbol{A} = \bigl[\begin{smallmatrix}0 & 1\\ 0 & 0\end{smallmatrix}\bigr]$, $\lambda_{1} = \lambda_{2} = 0$ gives $(\sum_{\ell=1}^{2} \lambda_{\ell}^{2})^{1/2} = 0 < 1 = \|\boldsymbol{A}\|_{F}$ (by Schur's inequality, $\sum_{\ell=1}^{m} |\lambda_{\ell}|^{2} \le \|\boldsymbol{A}\|_{F}^{2}$ always holds, with equality iff $\boldsymbol{A}$ is normal).

**Note.** The derivation ('To see this, by the spectral decomposition ...') immediately follows the claim and ends with (A.16). Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1107-1113; proof lines 1114-1118; manuscript p. 977.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3247-L3288)

---

### Result (A.23 Frobenius norm of an outer product)

**Depends on:** Result (A.5 trace of a matrix product), Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm), Definition (A.23 Frobenius norm)

**Regime.** Deterministic; m x 1 real vectors a and b.

**Delivers.** Outer-product Frobenius norm identities ||ab'||_F = ||a|| ||b|| and ||aa'||_F = ||a||^2 in (A.17).

**Statement.**
A useful calculation is for any $m \times 1$ vectors $\boldsymbol{a}$ and $\boldsymbol{b}$, using (A.1),

$$
\left\|\boldsymbol{a} \boldsymbol{b}^{\prime}\right\|_{F}=\operatorname{tr}\left(\boldsymbol{b} \boldsymbol{a}^{\prime} \boldsymbol{a} \boldsymbol{b}^{\prime}\right)^{1 / 2}=\left(\boldsymbol{b}^{\prime} \boldsymbol{b} \boldsymbol{a}^{\prime} \boldsymbol{a}\right)^{1 / 2}=\|\boldsymbol{a}\|\|\boldsymbol{b}\|
$$

and in particular

$$
\left\|\boldsymbol{a} \boldsymbol{a}^{\prime}\right\|_{F}=\|\boldsymbol{a}\|^{2} . \tag{A.17}
$$

**Referenced equations:**

$$
\operatorname{tr}(\boldsymbol{A} \boldsymbol{B})=\operatorname{tr}(\boldsymbol{B} \boldsymbol{A}) . \tag{A.1}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (rectangular extension and complete verification): Although stated for $m \times 1$ vectors $\boldsymbol{a}$ and $\boldsymbol{b}$, the identity $\|\boldsymbol{ab}^{\prime}\|_{F} = \|\boldsymbol{a}\|\,\|\boldsymbol{b}\|$ holds for arbitrary dimensions $\boldsymbol{a} \in \mathbb{R}^{m}$ and $\boldsymbol{b} \in \mathbb{R}^{k}$ ($m, k \ge 1$, so $\boldsymbol{ab}^{\prime} \in \mathbb{R}^{m \times k}$). *Proof*: By `Definition (A.23 Frobenius norm)` and $(\boldsymbol{XY})^{\prime} = \boldsymbol{Y}^{\prime}\boldsymbol{X}^{\prime}$, $\|\boldsymbol{ab}^{\prime}\|_{F}^{2} = \operatorname{tr}((\boldsymbol{ab}^{\prime})^{\prime}(\boldsymbol{ab}^{\prime})) = \operatorname{tr}(\boldsymbol{ba}^{\prime}\boldsymbol{ab}^{\prime})$; applying `Result (A.5 trace of a matrix product)` to $\boldsymbol{ba}^{\prime}\boldsymbol{a} \in \mathbb{R}^{k \times 1}$ and $\boldsymbol{b}^{\prime} \in \mathbb{R}^{1 \times k}$ (whose $1 \times 1$ product equals its trace) gives $\operatorname{tr}((\boldsymbol{ba}^{\prime}\boldsymbol{a})\boldsymbol{b}^{\prime}) = \operatorname{tr}(\boldsymbol{b}^{\prime}\boldsymbol{ba}^{\prime}\boldsymbol{a}) = (\boldsymbol{b}^{\prime}\boldsymbol{b})(\boldsymbol{a}^{\prime}\boldsymbol{a}) = \|\boldsymbol{a}\|^{2}\|\boldsymbol{b}\|^{2}$ (equivalently, $\sum_{i=1}^{m}\sum_{j=1}^{k}(a_{i}b_{j})^{2} = (\sum_{i=1}^{m} a_{i}^{2})(\sum_{j=1}^{k} b_{j}^{2})$), and taking non-negative square roots yields $\|\boldsymbol{ab}^{\prime}\|_{F} = \|\boldsymbol{a}\|\,\|\boldsymbol{b}\|$ and (A.17) at $\boldsymbol{b} = \boldsymbol{a}$.

**Note.** The single-sentence statement writes out the intermediate trace steps $\operatorname{tr}(\boldsymbol{b}\boldsymbol{a}^{\prime}\boldsymbol{a}\boldsymbol{b}^{\prime})^{1/2}=(\boldsymbol{b}^{\prime}\boldsymbol{b}\boldsymbol{a}^{\prime}\boldsymbol{a})^{1/2}=\|\boldsymbol{a}\|\|\boldsymbol{b}\|$ directly using (A.1). Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1120-1130; manuscript p. 977.

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3301-L3308)

---

### Definition (A.23 spectral norm)

**Depends on:** Definition (A.9 characteristic equation eigenvalues and eigenvectors), Definition (A.12 singular values)

**Statement.**
The **spectral norm** of an $m \times k$ real matrix $\boldsymbol{A}$ is its largest singular value

$$
\|\boldsymbol{A}\|=\sigma_{\max }(\boldsymbol{A})=\left(\lambda_{\max }\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)\right)^{1 / 2}
$$

where $\lambda_{\max }(\boldsymbol{B})$ denotes the largest eigenvalue of the matrix $\boldsymbol{B}$. Notice that

$$
\lambda_{\max }\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)=\left\|\boldsymbol{A}^{\prime} \boldsymbol{A}\right\|
$$

so

$$
\|\boldsymbol{A}\|=\left\|\boldsymbol{A}^{\prime} \boldsymbol{A}\right\|^{1 / 2} .
$$

If $\boldsymbol{A}$ is $m \times m$ and symmetric with eigenvalues $\lambda_{j}$ then $\|\boldsymbol{A}\|=\max _{j \leq m}\left|\lambda_{j}\right|$.

**Note (addendum).** Mathematical completion (verification of the three stated spectral-norm identities): Let $\boldsymbol{A} \in \mathbb{R}^{m \times k}$ ($m, k \ge 1$; Horn and Johnson (2012, Example 5.6.6)). (1) Because $\boldsymbol{A}^{\prime}\boldsymbol{A} \ge 0$ (`Theorem A.4` item 1), all its eigenvalues are real and non-negative (`Theorem A.4` item 4), so $\|\boldsymbol{A}\| := (\lambda_{\max}(\boldsymbol{A}^{\prime}\boldsymbol{A}))^{1/2} \ge 0$ is well-defined, and item 4 of `Theorem A.2` gives $\|\boldsymbol{A}^{\prime}\| = (\lambda_{\max}(\boldsymbol{AA}^{\prime}))^{1/2} = \|\boldsymbol{A}\|$. (2) *Proof of $\lambda_{\max}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \|\boldsymbol{A}^{\prime}\boldsymbol{A}\|$ ($C^{*}$-identity)*: Set $\boldsymbol{M} := \boldsymbol{A}^{\prime}\boldsymbol{A} \ge 0$; by `Theorem A.3` and `Theorem A.4`, $\boldsymbol{M} = \boldsymbol{HDH}^{\prime}$ with $\boldsymbol{H}^{\prime}\boldsymbol{H} = \boldsymbol{I}_{k}$ and $d_{j} \ge 0$, so $\boldsymbol{M}^{\prime}\boldsymbol{M} = \boldsymbol{M}^{2} = \boldsymbol{HD}^{2}\boldsymbol{H}^{\prime}$ has largest eigenvalue $\lambda_{\max}(\boldsymbol{M}^{2}) = \max_{1 \le j \le k} d_{j}^{2} = (\max_{1 \le j \le k} d_{j})^{2} = (\lambda_{\max}(\boldsymbol{M}))^{2}$, giving $\|\boldsymbol{A}^{\prime}\boldsymbol{A}\| = \lambda_{\max}(\boldsymbol{M}^{2})^{1/2} = \lambda_{\max}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \|\boldsymbol{A}\|^{2}$ and hence $\|\boldsymbol{A}\| = \|\boldsymbol{A}^{\prime}\boldsymbol{A}\|^{1/2}$. (3) *Symmetric case*: If $\boldsymbol{A} = \boldsymbol{A}^{\prime} \in \mathbb{R}^{m \times m}$ has real eigenvalues $\lambda_{1}, \dots, \lambda_{m}$ (`Theorem A.3`), then $\boldsymbol{A}^{\prime}\boldsymbol{A} = \boldsymbol{A}^{2} = \boldsymbol{H\Lambda}^{2}\boldsymbol{H}^{\prime}$ has eigenvalues $\lambda_{1}^{2}, \dots, \lambda_{m}^{2}$, so $\|\boldsymbol{A}\| = (\max_{1 \le j \le m} \lambda_{j}^{2})^{1/2} = \max_{1 \le j \le m} |\lambda_{j}|$ (symmetry is essential: $\boldsymbol{A} = \bigl[\begin{smallmatrix}0 & 2\\ 0 & 0\end{smallmatrix}\bigr]$ has $\max_{j}|\lambda_{j}| = 0 < 2 = \|\boldsymbol{A}\|$).

**Note.** Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1132-1150; manuscript p. 977-978.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.23 equivalence of spectral and Frobenius norms)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Theorem A.2, Theorem A.4, Definition (A.23 Frobenius norm), Result (A.23 Frobenius norm of an outer product), Definition (A.23 spectral norm)

**Regime.** Deterministic; m x k real matrix A of rank r (and rank-1 outer product ab' in the opening identity).

**Delivers.** Norm-equivalence bounds ||A|| <= ||A||_F <= sqrt(r) ||A|| in (A.18)-(A.19), with equality when rank(A) = 1.

**Statement.**
The Frobenius and spectral norms are closely related. They are equivalent when applied to a matrix of rank 1, because $\left\|\boldsymbol{a} \boldsymbol{b}^{\prime}\right\|=\|\boldsymbol{a}\|\|\boldsymbol{b}\|=\left\|\boldsymbol{a} \boldsymbol{b}^{\prime}\right\|_{F}$.
In general, for $m \times k$ matrix $\boldsymbol{A}$ with rank $r$

$$
\|\boldsymbol{A}\|=\left(\lambda_{\max }\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)\right)^{1 / 2} \leq\left(\sum_{j=1}^{k} \lambda_{j}\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)\right)^{1 / 2}=\|\boldsymbol{A}\|_{F} . \tag{A.18}
$$

Since $\boldsymbol{A}^{\prime} \boldsymbol{A}$ also has rank at most $r$ it has at most $r$ non-zero eigenvalues, and hence

$$
\|\boldsymbol{A}\|_{F}=\left(\sum_{j=1}^{k} \lambda_{j}\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)\right)^{1 / 2}=\left(\sum_{j=1}^{r} \lambda_{j}\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)\right)^{1 / 2} \leq\left(r \lambda_{\max }\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)\right)^{1 / 2}=\sqrt{r}\|\boldsymbol{A}\| . \tag{A.19}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (complete proof of rank-one equality and rank-$r$ bounds (A.18)–(A.19)): Let $\boldsymbol{A} \in \mathbb{R}^{m \times k}$ ($m, k \ge 1$) have $\operatorname{rank}(\boldsymbol{A}) = r \le \min(m, k)$ (Horn and Johnson (2012, Section 5.6)). (1) *Rank-one outer product*: For $\boldsymbol{a} \in \mathbb{R}^{m}$ and $\boldsymbol{b} \in \mathbb{R}^{k}$, if $\boldsymbol{a} = \boldsymbol{0}$ or $\boldsymbol{b} = \boldsymbol{0}$ then $\|\boldsymbol{ab}^{\prime}\| = 0 = \|\boldsymbol{a}\|\,\|\boldsymbol{b}\| = \|\boldsymbol{ab}^{\prime}\|_{F}$; otherwise $\boldsymbol{M} := (\boldsymbol{ab}^{\prime})^{\prime}(\boldsymbol{ab}^{\prime}) = (\boldsymbol{a}^{\prime}\boldsymbol{a})\boldsymbol{bb}^{\prime} \in \mathbb{R}^{k \times k}$ satisfies $\boldsymbol{Mb} = (\boldsymbol{a}^{\prime}\boldsymbol{a})(\boldsymbol{b}^{\prime}\boldsymbol{b})\boldsymbol{b} = \|\boldsymbol{a}\|^{2}\|\boldsymbol{b}\|^{2}\boldsymbol{b}$ and $\boldsymbol{Mu} = \boldsymbol{0}$ for all $\boldsymbol{u} \perp \boldsymbol{b}$, so $\lambda_{\max}(\boldsymbol{M}) = \|\boldsymbol{a}\|^{2}\|\boldsymbol{b}\|^{2}$ and $\|\boldsymbol{ab}^{\prime}\| = \|\boldsymbol{a}\|\,\|\boldsymbol{b}\| = \|\boldsymbol{ab}^{\prime}\|_{F}$ (`Result (A.23 Frobenius norm of an outer product)`). (2) *Proof of (A.18)–(A.19)*: If $r = 0$, $\boldsymbol{A} = \boldsymbol{0}$ and $0 \le 0 \le 0$. For $r \ge 1$, $\boldsymbol{A}^{\prime}\boldsymbol{A} \in \mathbb{R}^{k \times k}$ satisfies $\boldsymbol{A}^{\prime}\boldsymbol{A} \ge 0$ (`Theorem A.4` item 1) and $\operatorname{rank}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \operatorname{rank}(\boldsymbol{A}) = r$ (`Definition (A.6 matrix rank nonsingularity and inverse)`), so by items 4 and 5 of `Theorem A.4` its ordered eigenvalues satisfy $\lambda_{1}(\boldsymbol{A}^{\prime}\boldsymbol{A}) \ge \dots \ge \lambda_{r}(\boldsymbol{A}^{\prime}\boldsymbol{A}) > 0 = \lambda_{r+1}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \dots = \lambda_{k}(\boldsymbol{A}^{\prime}\boldsymbol{A})$, while item 2 of `Theorem A.2` and `Definition (A.23 Frobenius norm)` give $\sum_{j=1}^{k} \lambda_{j}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \operatorname{tr}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \|\boldsymbol{A}\|_{F}^{2}$. Since $\lambda_{j}(\boldsymbol{A}^{\prime}\boldsymbol{A}) \ge 0$, $\lambda_{1}(\boldsymbol{A}^{\prime}\boldsymbol{A}) \le \sum_{j=1}^{r} \lambda_{j}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \|\boldsymbol{A}\|_{F}^{2} \le r\lambda_{1}(\boldsymbol{A}^{\prime}\boldsymbol{A})$; taking non-negative square roots yields $\|\boldsymbol{A}\| \le \|\boldsymbol{A}\|_{F} \le \sqrt{r}\,\|\boldsymbol{A}\| \le \sqrt{\min(m, k)}\,\|\boldsymbol{A}\|$ (with equality on the left iff $r \le 1$, and equality $\|\boldsymbol{A}\|_{F} = \sqrt{r}\,\|\boldsymbol{A}\|$ iff $\sigma_{1}(\boldsymbol{A}) = \dots = \sigma_{r}(\boldsymbol{A})$).

**Note.** Displays (A.18) and (A.19) in the statement write out the intermediate eigenvalue inequalities directly. Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1152-1163; manuscript p. 978.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3431-L3545). Also: [`result_A_23_equivalence_spectral_frobenius_norms_equality_cases`](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3547-L3665)

---

### Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms)

**Depends on:** Definition (A.4 matrix multiplication), Definition (A.22 vector norm and seminorm)

**Statement.**
Given any vector norm $\|\boldsymbol{a}\|$ the **induced matrix norm** is defined as

$$
\|\boldsymbol{A}\|=\sup _{\boldsymbol{x}^{\prime} \boldsymbol{x}=1}\|\boldsymbol{A} \boldsymbol{x}\|=\sup _{\boldsymbol{x} \neq 0} \frac{\|\boldsymbol{A} \boldsymbol{x}\|}{\|\boldsymbol{x}\|} .
$$

For any vector $\boldsymbol{x}$ by the definition of the induced norm $\|\boldsymbol{A} \boldsymbol{x}\| \leq\|\boldsymbol{A}\|\|\boldsymbol{x}\|$, a property which is called **consistent norms**.

A matrix norm which satisfies this property is called a **sub-multiplicative norm** and is a matrix form of the Schwarz inequality.

**Note (addendum).** The display defining the induced matrix norm for a general vector norm $\|\cdot\|$ (as well as the displays in Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)) writes the constraint under $\sup$ as $\boldsymbol{x}^{\prime}\boldsymbol{x}=1$, which is the Euclidean unit sphere rather than $\|\boldsymbol{x}\|=1$. For a non-Euclidean vector norm $\|\cdot\|$, $\sup_{\boldsymbol{x}\neq 0}\|\boldsymbol{A}\boldsymbol{x}\|/\|\boldsymbol{x}\|$ equals $\sup_{\|\boldsymbol{x}\|=1}\|\boldsymbol{A}\boldsymbol{x}\|$, not $\sup_{\boldsymbol{x}^{\prime}\boldsymbol{x}=1}\|\boldsymbol{A}\boldsymbol{x}\|$ (for instance, under $\|\cdot\|_1$ on $\mathbb{R}^2$, $\sup_{\boldsymbol{x}^{\prime}\boldsymbol{x}=1}\|\boldsymbol{I}_2\boldsymbol{x}\|_1=\sqrt{2}\neq 1$). In the sliced statement, "this property" in the sub-multiplicative-norm sentence refers to $\|\boldsymbol{AB}\| \le \|\boldsymbol{A}\|\,\|\boldsymbol{B}\|$ (the display in `Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)`), not to the consistency inequality $\|\boldsymbol{Ax}\| \le \|\boldsymbol{A}\|\,\|\boldsymbol{x}\|$.

**Note (addendum).** Mathematical completion (finiteness, attainment, and rectangular domain/codomain norms): For rectangular $\boldsymbol{A} \in \mathbb{R}^{m \times k}$ ($m, k \ge 1$), the induced operator norm pairs a vector norm $\|\cdot\|_{\alpha}$ on $\mathbb{R}^{k}$ with a vector norm $\|\cdot\|_{\beta}$ on $\mathbb{R}^{m}$ via $\|\boldsymbol{A}\|_{\alpha \to \beta} := \sup_{\|\boldsymbol{x}\|_{\alpha}=1}\|\boldsymbol{Ax}\|_{\beta} = \sup_{\boldsymbol{x} \ne \boldsymbol{0}}\frac{\|\boldsymbol{Ax}\|_{\beta}}{\|\boldsymbol{x}\|_{\alpha}}$ (correcting $\boldsymbol{x}^{\prime}\boldsymbol{x} = 1$ to $\|\boldsymbol{x}\|_{\alpha} = 1$; see addendum and Horn and Johnson (2012, Definition 5.6.1)). *Well-posedness (finiteness and attainment of $\sup$)*: For any vector norm $\|\cdot\|$ on $\mathbb{R}^{k}$, triangle inequality and homogeneity give $\|\boldsymbol{x}\| = \|\sum_{j=1}^{k} x_{j}\boldsymbol{e}_{j}\| \le (\max_{1 \le j \le k}\|\boldsymbol{e}_{j}\|)\|\boldsymbol{x}\|_{1}$ and $|\|\boldsymbol{x}\| - \|\boldsymbol{y}\|| \le \|\boldsymbol{x} - \boldsymbol{y}\|$, so $\|\cdot\|$ is continuous on $\mathbb{R}^{k}$. On the compact $\ell_{1}$-sphere $S_{1} := \{\boldsymbol{u} \in \mathbb{R}^{k} : \|\boldsymbol{u}\|_{1} = 1\}$ (closed and bounded in $\mathbb{R}^{k}$), continuity and definiteness ($\boldsymbol{0} \notin S_{1} \implies \|\boldsymbol{u}\| > 0$) yield $c_{*} := \min_{\boldsymbol{u} \in S_{1}}\|\boldsymbol{u}\| > 0$, so $\|\boldsymbol{x}\|_{1} \le c_{*}^{-1}\|\boldsymbol{x}\|$ for all $\boldsymbol{x} \in \mathbb{R}^{k}$. Hence $S_{\alpha} := \{\boldsymbol{x} \in \mathbb{R}^{k} : \|\boldsymbol{x}\|_{\alpha} = 1\}$ is closed and bounded (compact), and the continuous function $\boldsymbol{x} \mapsto \|\boldsymbol{Ax}\|_{\beta}$ attains a finite maximum on $S_{\alpha}$. Scale invariance $\frac{\|\boldsymbol{Ax}\|_{\beta}}{\|\boldsymbol{x}\|_{\alpha}} = \|\boldsymbol{A}(\boldsymbol{x}/\|\boldsymbol{x}\|_{\alpha})\|_{\beta}$ equates the two suprema, and the consistent-norm bound $\|\boldsymbol{Ax}\|_{\beta} \le \|\boldsymbol{A}\|_{\alpha \to \beta}\|\boldsymbol{x}\|_{\alpha}$ holds at $\boldsymbol{x} = \boldsymbol{0}$ ($0 \le 0$) and for $\boldsymbol{x} \ne \boldsymbol{0}$ by multiplying $\frac{\|\boldsymbol{Ax}\|_{\beta}}{\|\boldsymbol{x}\|_{\alpha}} \le \|\boldsymbol{A}\|_{\alpha \to \beta}$ by $\|\boldsymbol{x}\|_{\alpha} > 0$.

**Note.** Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1165-1169, 1177-1177, 1185-1185; manuscript p. 978.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)

**Depends on:** Definition (A.3 matrix addition), Definition (A.4 matrix multiplication), Definition (A.22 vector norm and seminorm), Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms)

**Regime.** Deterministic; conformable matrices A and B under an induced matrix norm ||.||.

**Delivers.** Triangle inequality ||A + B|| <= ||A|| + ||B|| and sub-multiplicativity ||AB|| <= ||A|| ||B|| for induced matrix norms.

**Statement.**
To see that this is a norm we need to check that it satisfies the triangle inequality. Indeed

$$
\|\boldsymbol{A}+\boldsymbol{B}\|=\sup _{\boldsymbol{x}^{\prime} \boldsymbol{x}=1}\|\boldsymbol{A} \boldsymbol{x}+\boldsymbol{B} \boldsymbol{x}\| \leq \sup _{\boldsymbol{x}^{\prime} \boldsymbol{x}=1}\|\boldsymbol{A} \boldsymbol{x}\|+\sup _{\boldsymbol{x}^{\prime} \boldsymbol{x}=1}\|\boldsymbol{B} \boldsymbol{x}\|=\|\boldsymbol{A}\|+\|\boldsymbol{B}\| .
$$

Let $\boldsymbol{A}$ and $\boldsymbol{B}$ be conformable and $\|\boldsymbol{A}\|$ an induced matrix norm. Then using the property of consistent norms

$$
\|\boldsymbol{A B}\|=\sup _{\boldsymbol{x}^{\prime} \boldsymbol{x}=1}\|\boldsymbol{A B x}\| \leq \sup _{\boldsymbol{x}^{\prime} \boldsymbol{x}=1}\|\boldsymbol{A}\|\|\boldsymbol{B} \boldsymbol{x}\|=\|\boldsymbol{A}\|\|\boldsymbol{B}\| .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (verification of all three norm axioms and sub-multiplicativity under $\|\boldsymbol{x}\| = 1$): Replacing the printed constraint $\boldsymbol{x}^{\prime}\boldsymbol{x} = 1$ by the inducing unit sphere $\|\boldsymbol{x}\| = 1$ (see addendum on `Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms)`; Horn and Johnson (2012, Theorem 5.6.2)), let $\boldsymbol{A}, \boldsymbol{B} \in \mathbb{R}^{m \times k}$ and $\boldsymbol{C} \in \mathbb{R}^{k \times n}$ (with compatible vector norms on $\mathbb{R}^{n}, \mathbb{R}^{k}, \mathbb{R}^{m}$): (1) *Homogeneity*: $\|c\boldsymbol{A}\| = \sup_{\|\boldsymbol{x}\|=1}\|c\boldsymbol{Ax}\| = \sup_{\|\boldsymbol{x}\|=1}|c|\,\|\boldsymbol{Ax}\| = |c|\sup_{\|\boldsymbol{x}\|=1}\|\boldsymbol{Ax}\| = |c|\,\|\boldsymbol{A}\|$. (2) *Definiteness*: If $\|\boldsymbol{A}\| = 0$, then for each standard basis vector $\boldsymbol{e}_{j} \in \mathbb{R}^{k}$ ($\|\boldsymbol{e}_{j}\| > 0$), consistent norms give $0 \le \|\boldsymbol{a}_{j}\| = \|\boldsymbol{Ae}_{j}\| \le \|\boldsymbol{A}\|\,\|\boldsymbol{e}_{j}\| = 0$, forcing $\boldsymbol{a}_{j} = \boldsymbol{0}$ for every column $j = 1, \dots, k$ and hence $\boldsymbol{A} = \boldsymbol{0}$. (3) *Triangle inequality*: For every $\|\boldsymbol{x}\| = 1$, $\|(\boldsymbol{A} + \boldsymbol{B})\boldsymbol{x}\| \le \|\boldsymbol{Ax}\| + \|\boldsymbol{Bx}\| \le \|\boldsymbol{A}\| + \|\boldsymbol{B}\|$; taking $\sup_{\|\boldsymbol{x}\|=1}$ yields $\|\boldsymbol{A} + \boldsymbol{B}\| \le \|\boldsymbol{A}\| + \|\boldsymbol{B}\|$. (4) *Sub-multiplicativity*: For every $\boldsymbol{x} \in \mathbb{R}^{n}$ with $\|\boldsymbol{x}\| = 1$, applying the consistent-norm bound twice gives $\|\boldsymbol{ACx}\| \le \|\boldsymbol{A}\|\,\|\boldsymbol{Cx}\| \le \|\boldsymbol{A}\|\,\|\boldsymbol{C}\|\,\|\boldsymbol{x}\| = \|\boldsymbol{A}\|\,\|\boldsymbol{C}\|$, and taking $\sup_{\|\boldsymbol{x}\|=1}$ gives $\|\boldsymbol{AC}\| \le \|\boldsymbol{A}\|\,\|\boldsymbol{C}\|$ (note also $\|\boldsymbol{I}_{k}\| = 1$, whereas non-induced vector norms on matrices need not be sub-multiplicative: $\|\boldsymbol{M}\|_{\max} := \max_{i,j}|m_{ij}|$ fails sub-multiplicativity on $\boldsymbol{E} = \bigl[\begin{smallmatrix}1 & 1\\ 1 & 1\end{smallmatrix}\bigr]$, since $\|\boldsymbol{E}^{2}\|_{\max} = 2 > 1 = \|\boldsymbol{E}\|_{\max}^{2}$; Horn and Johnson (2012, Eq. (5.6.0.3))).

**Note.** Both displays write out the supremum bounds directly from the vector triangle inequality and consistent-norm property; as noted in Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms), both print $\boldsymbol{x}^{\prime}\boldsymbol{x}=1$ under $\sup$ in place of $\|\boldsymbol{x}\|=1$. Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1171-1175, 1179-1183; manuscript p. 978.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3378-L3393)

---

### Result (A.23 spectral norm induced by the Euclidean norm)

**Depends on:** Result (A.15 quadratic form and trace extrema), Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm), Definition (A.23 spectral norm), Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms), Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)

**Regime.** Deterministic; m x k real matrix A under the Euclidean vector norm.

**Delivers.** Identification of the Euclidean-induced matrix norm with the spectral norm ||A||, yielding consistency with the Euclidean vector norm and sub-multiplicativity.

**Statement.**
The matrix norm induced by the Euclidean vector norm is the spectral norm.

It follows that the spectral norm is consistent with the Euclidean norm and is sub-multiplicative.

**Proof.**
Indeed,

$$
\sup _{\boldsymbol{x}^{\prime} \boldsymbol{x}=1}\|\boldsymbol{A} \boldsymbol{x}\|^{2}=\sup _{\boldsymbol{x}^{\prime} \boldsymbol{x}=1} \boldsymbol{x}^{\prime} \boldsymbol{A}^{\prime} \boldsymbol{A} \boldsymbol{x}=\lambda_{\max }\left(\boldsymbol{A}^{\prime} \boldsymbol{A}\right)=\|\boldsymbol{A}\|^{2} .
$$

**Note (addendum).** Mathematical completion: Assume $m, k \ge 1$ and $\boldsymbol{A} \in \mathbb{R}^{m \times k}$ (Horn and Johnson (2012, Example 5.6.6)). Under the Euclidean norms on $\mathbb{R}^{k}$ and $\mathbb{R}^{m}$, the inducing unit sphere $\{\boldsymbol{x} \in \mathbb{R}^{k} : \|\boldsymbol{x}\|_{2} = 1\}$ coincides with $\{\boldsymbol{x} \in \mathbb{R}^{k} : \boldsymbol{x}^{\prime}\boldsymbol{x} = 1\}$. Because $u \mapsto u^{2}$ is continuous and strictly increasing on $[0, \infty)$, $(\sup_{\boldsymbol{x}^{\prime}\boldsymbol{x}=1}\|\boldsymbol{Ax}\|_{2})^{2} = \sup_{\boldsymbol{x}^{\prime}\boldsymbol{x}=1}\|\boldsymbol{Ax}\|_{2}^{2} = \sup_{\boldsymbol{x}^{\prime}\boldsymbol{x}=1}\boldsymbol{x}^{\prime}\boldsymbol{A}^{\prime}\boldsymbol{Ax}$; since $\boldsymbol{A}^{\prime}\boldsymbol{A} \in \mathbb{R}^{k \times k}$ is real symmetric (`Theorem A.4` item 1), `Result (A.15 quadratic form and trace extrema)` (Horn and Johnson (2012, Theorem 4.2.2)) shows the maximum is attained and equals $\lambda_{\max}(\boldsymbol{A}^{\prime}\boldsymbol{A}) = \|\boldsymbol{A}\|^{2}$ (`Definition (A.23 spectral norm)`), and taking non-negative square roots proves $\sup_{\|\boldsymbol{x}\|_{2}=1}\|\boldsymbol{Ax}\|_{2} = \|\boldsymbol{A}\|$. Combining `Definition (A.23 induced matrix norm and consistent and sub-multiplicative norms)`, `Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)`, and `Result (A.23 equivalence of spectral and Frobenius norms)` then yields Euclidean consistency $\|\boldsymbol{Ax}\|_{2} \le \|\boldsymbol{A}\|\,\|\boldsymbol{x}\|_{2}$ and the sub-multiplicative chain $\|\boldsymbol{AB}\| \le \|\boldsymbol{A}\|\,\|\boldsymbol{B}\| \le \|\boldsymbol{A}\|_{F}\|\boldsymbol{B}\|_{F}$ for all conformable $\boldsymbol{A} \in \mathbb{R}^{m \times k}$ and $\boldsymbol{B} \in \mathbb{R}^{k \times n}$.

**Note.** The single-display derivation ('Indeed, ...') sits between the opening claim and the concluding sentence. Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1187-1187, 1194-1194; proof lines 1188-1192; manuscript p. 978.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3395-L3429)
