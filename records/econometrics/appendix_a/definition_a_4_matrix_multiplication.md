[Econometrics: records](../README.md) / [`appendix_a`](README.md)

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
