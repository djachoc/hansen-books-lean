[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Procedure (A.18 QR solution method for linear systems)

**Depends on:** Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Result (A.17 existence of the QR decomposition), Definition (A.18 linear system of equations)

**Statement.**
(2) Solving by **QR Decomposition**

First, compute the QR decomposition $𝑨=𝑸 𝑹$ where $𝑸$ is a $k \times k$ orthogonal matrix, and $𝑹$ is $k \times k$ and upper triangular. This is is done numerically (typically by the Householder algorithm) as described in Section A.17. This means that (A.13) can be written as $𝑸 𝑹 𝒃=𝒄$. Premultiplying by $𝑸^{\prime}$ and observing $𝑸^{\prime} 𝑸=𝑰 _ {k}$ we obtain $𝑹 𝒃=𝑸^{\prime} 𝒄 \stackrel{\text { def }}{=} 𝒅$. This system can be written as

$$
    \begin{aligned}
    r _ {11} b _ {1}+r _ {12} b _ {2}+\cdots+r _ {1, k-1} b _ {k-2}+r _ {1 k} b _ {k} & =d _ {1} \cr
    r _ {22} b _ {2}+\cdots+r _ {2, k-1} b _ {k-2}+r _ {2 k} b _ {k} & =d _ {2} \cr
    \vdots & \cr
    r _ {k-1, k-1} b _ {k-2}+r _ {k-1, k} b _ {k} & =d _ {k-1} \cr
    r _ {k k} b _ {k} & =d _ {k} .
    \end{aligned}
$$

This can be solved by **backwards recursion**

$$
    \begin{aligned}
    b _ {k} & =d _ {k} / r _ {k k} \cr
    b _ {k-1} & =\left(d _ {k-1}-r _ {k-1, k} b _ {k}\right) / r _ {k-1, k-1} \cr
    & \vdots \cr
    b _ {1} & =\left(d _ {1}-r _ {12} b _ {2}-\cdots-r _ {1 k} b _ {k}\right) / r _ {11} .
    \end{aligned}
$$

To summarize, the **QR solution method** is

1. Numerically compute the QR decomposition $𝑨=𝑸 𝑹$.
2. Calculate $𝒅=𝑸^{\prime} 𝒄$.
3. Solve for $𝒃$ by backward recursion.

**Referenced equations:**

$$
    𝑨 𝒃=𝒄 \qquad (\text{A.13})
$$

**Note (printed slip).** In the expanded upper-triangular system $𝑹𝒃=𝒅$, the $(k-1)$-th column terms print $r _ {1,k-1}b _ {k-2}$, $r _ {2,k-1}b _ {k-2}$, and $r _ {k-1,k-1}b _ {k-2}$; read $b _ {k-1}$ in place of $b _ {k-2}$ in all three rows.

**Note (addendum).** Mathematical completion: Well-posedness of Step 3 (backward recursion without division by zero) requires $\mathop{\mathrm{rank}}\nolimits(𝑨) = k$: given nonsingular $𝑨 = 𝑸𝑹$ with orthogonal $𝑸 \in ℝ^{k \times k}$ ($𝑸^{\prime}𝑸 = 𝑰 _ {k}$, $\mathop{\mathrm{det}}\nolimits 𝑸 = \pm 1$) and upper-triangular $𝑹 = (r _ {ij}) \in ℝ^{k \times k}$, items 3, 9, 10, and 11 of `Theorem A.1` yield $0 \ne \mathop{\mathrm{det}}\nolimits 𝑨 = (\mathop{\mathrm{det}}\nolimits 𝑸)(\mathop{\mathrm{det}}\nolimits 𝑹) = (\pm 1)\prod _ {j=1}^{k} r _ {jj}$, which guarantees $r _ {jj} \ne 0$ for every $j = 1, \dots, k$. Consequently, setting $𝒅 := 𝑸^{\prime}𝒄$, the backward recursion $b _ {k} = d _ {k}/r _ {k k}$ and $b _ {j} = (d _ {j} - \sum _ {m=j+1}^{k} r _ {jm}b _ {m})/r _ {jj}$ for $j = k - 1, k - 2, \dots, 1$ (correcting the printed $b _ {k-2}$ typo noted in the printed-slip remark) is well-defined and uniquely computes $𝒃 = 𝑹^{-1}𝑸^{\prime}𝒄 = 𝑨^{-1}𝒄$.

**Note.** Section A.18 Solving Linear Systems. Source passage: Appendix_A/Appendix_A.md, lines 871-900; manuscript p. 973.
