[Econometrics: records](../README.md) / [`appendix_a`](README.md)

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
