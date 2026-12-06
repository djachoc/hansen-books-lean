[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.5

**Depends on:** none

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.5** Show (7.13)-(7.16).

**Referenced equations:**

$$
    𝑽 _ {\boldsymbol{\beta}}=\left[\begin{array}{ll}
    𝑽 _ {11} & 𝑽 _ {12} \cr
    𝑽 _ {21} & 𝑽 _ {22}
    \end{array}\right] \qquad (7.13)
$$

$$
    \begin{aligned}
    & 𝑽 _ {11}=𝑸 _ {11 \cdot 2}^{-1}\left(\Omega _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {21}-\Omega _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}+𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {22} 𝑸 _ {22}^{-1} 𝑸 _ {21}\right) 𝑸 _ {11 \cdot 2}^{-1}  \qquad (7.14)
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝑽 _ {21}=𝑸 _ {22 \cdot 1}^{-1}\left(\Omega _ {21}-𝑸 _ {21} 𝑸 _ {11}^{-1} \Omega _ {11}-\Omega _ {22} 𝑸 _ {22}^{-1} 𝑸 _ {21}+𝑸 _ {21} 𝑸 _ {11}^{-1} \Omega _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}\right) 𝑸 _ {11 \cdot 2}^{-1}  \qquad (7.15)
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝑽 _ {22}=𝑸 _ {22 \cdot 1}^{-1}\left(\Omega _ {22}-𝑸 _ {21} 𝑸 _ {11}^{-1} \Omega _ {12}-\Omega _ {21} 𝑸 _ {11}^{-1} 𝑸 _ {12}+𝑸 _ {21} 𝑸 _ {11}^{-1} \Omega _ {11} 𝑸 _ {11}^{-1} 𝑸 _ {12}\right) 𝑸 _ {22 \cdot 1}^{-1} . \qquad (7.16)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume conformal ${2 \times 2}$ block partitions of symmetric positive definite $𝑸 _ {XX} \gt 0$ (which guarantees $𝑸 _ {11} \gt 0$, $𝑸 _ {22} \gt 0$, $𝑸 _ {11 \cdot 2} \gt 0$, and $𝑸 _ {22 \cdot 1} \gt 0$) and symmetric $\Omega = \Omega'$ as defined in Section 7.4.

**Note.** Asks for a proof of the block covariance formulas (7.13)–(7.16). Section 7.4 defines the regressor partition, Schur complements and covariance blocks before the displays. Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1370-1370; manuscript p. 190.
