[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Procedure (A.18 Gauss-Jordan elimination)

**Depends on:** Definition (A.1 identity matrix), Definition (A.1 partitioned matrix), Definition (A.18 linear system of equations)

**Statement.**
(1) Solving by **Gaussian elimination**

The solution $𝒃$ in (A.13) is invariant to row operations; including multiplying an equation by nonzero numbers, and adding and subtracting equations from one another. To exploit this insight combine the known constants $𝑨$ and $𝒄$ into a $k \times(k+1)$ augmented matrix

$$
    [𝑨 \mid 𝒄] . \qquad (\text{A.14})
$$

The row operations described above are the same as multiplying rows of $[𝑨 \mid 𝒄]$ by non-zero numbers and adding and subtracting rows of $[𝑨 \mid 𝒄]$ from one another. Such operations do not change the solution $𝒃$. Gaussian elimination works by applying row operations to $[𝑨 \mid 𝒄]$ until the left section equals the identity matrix $𝑰 _ {k}$ and thus equals

$$
    \left[𝑰 _ {k} \mid 𝒅\right] . \qquad (\text{A.15})
$$

Since row operations do not alter the solution, this means that the solution $𝒃$ in (A.13) also satisfies $𝑰 _ {k} 𝒃=𝒅$ which implies $𝒃=𝒅$. Thus the solution $𝒃$ can be found as the right-most vector $𝒅$ in (A.15).

The Gauss-Jordan algorithm implements a sequence of row operations which obtains the solution for any pair (A.14) such that $𝑨$ is full rank. The algorithm is as follows.

For $r=1, \ldots, k$ :

1. Divide the elements of row $r$ by $a _ {r r}$. Thus make the changes
    (a) $a _ {r i} \mapsto a _ {r i} / a _ {r r}$ for $i=1, \ldots, k$
    (b) $c _ {r} \mapsto c _ {r} / a _ {r r}$
2. For rows $j \neq r$, subtract $a _ {j r}$ times row $r$ from row $j$. Thus make the changes
    (a) $a _ {j i} \mapsto a _ {j i}-a _ {j r} a _ {r i}$ for $i=1, \ldots, k$
    (b) $c _ {j} \mapsto c _ {j}-a _ {j r} c _ {r}$

**Referenced equations:**

$$
    𝑨 𝒃=𝒄 \qquad (\text{A.13})
$$

**Proof.**
Each pair of operations transforms a column of the matrix $𝑨$ into an column of the identity matrix $𝑰 _ {k}$, starting with the first column and working sequentially to the right. The first operation (dividing by $a _ {r r}$ ) normalizes the $r^{t h}$ diagonal element to unity. The second set of operations makes row operations to transform the remaining elements of the $r^{t h}$ column to equal zero. Since the previous columns are unit vectors they are unaffected by these operations.

**Note (addendum).** The text states that the algorithm obtains the solution for any full-rank $𝑨$, but Step 1 divides row $r$ by $a _ {r r}$ without partial pivoting (row swapping); when a pivot $a _ {r r}=0$ occurs (for example, $𝑨=\bigl[\substack{0\cr 1}\mkern4mu \substack{1\cr 0}\bigr]$), a row exchange with some $j\gt r$ satisfying $a _ {jr}\neq 0$ is required before dividing.

**Note (addendum).** Mathematical completion (elementary-matrix invariance and partial-pivoting invariant): Each elementary row operation—scaling row $r$ by ${\alpha \ne 0}$, adding $\beta$ times row $r$ to row $j \ne r$, or swapping rows $r$ and $j$—equals left-multiplication of $[𝑨\mid 𝒄]$ by a nonsingular elementary matrix $𝑬 _ {m} \in ℝ^{k \times k}$ (Horn and Johnson (2012, Section 0.4.3)): $𝑫 _ {r}(\alpha) = 𝑰 _ {k} + (\alpha - 1)𝒆 _ {r}𝒆 _ {r}^{\prime}$ ($𝑫 _ {r}(\alpha)^{-1} = 𝑫 _ {r}(\alpha^{-1}){}$), $𝑻 _ {jr}(\beta) = 𝑰 _ {k} + \beta 𝒆 _ {j}𝒆 _ {r}^{\prime}$ ($𝑻 _ {jr}(\beta)^{-1} = 𝑻 _ {jr}(-\beta){}$), or $𝑷 _ {rj} = 𝑰 _ {k} - (𝒆 _ {r} - 𝒆 _ {j})(𝒆 _ {r} - 𝒆 _ {j})^{\prime}$ ($𝑷 _ {r j}^{-1} = 𝑷 _ {r j}$). Setting $𝑬 := 𝑬 _ {M}\cdots 𝑬 _ {1}$ (nonsingular), $𝑨𝒃 = 𝒄 \iff {𝑬𝑨𝒃} = 𝑬𝒄$, so reducing $[𝑨\mid 𝒄]$ to $[𝑰 _ {k}\mid 𝒅]$ forces $𝑬 = 𝑨^{-1}$ and $𝒅 = 𝑬𝒄 = 𝑨^{-1}𝒄$. Without row swaps (see addendum), unpivoted Gauss–Jordan executes without division by zero ($a _ {rr} \ne 0$ at every step $r = 1, \dots, k$) **if and only if** all leading principal minors of the original matrix satisfy $\mathop{\mathrm{det}}\nolimits(𝑨 _ {1:r,1:r}) \ne 0$ for $r = 1, \dots, k$ (since row operations within rows $1, \dots, r$ leave $\mathop{\mathrm{det}}\nolimits(𝑨 _ {1:r,1:r})$ non-zero up to scaling, making the unnormalized $r$-th pivot $\mathop{\mathrm{det}}\nolimits(𝑨 _ {1:r,1:r})/\mathop{\mathrm{det}}\nolimits(𝑨 _ {1:r-1,1:r-1}){}$). For arbitrary nonsingular $𝑨$, inserting *partial pivoting* before Step 1—pick $j _ {\ast} \in \arg\max _ {r \le j \le k} \vert a _ {jr}\vert$ and swap rows $r$ and $j _ {\ast}$—guarantees $\vert a _ {j _ {\ast}r}\vert \gt 0$ at every stage $r$: because columns $1, \dots, r - 1$ have already been reduced to $[𝒆 _ {1}, \dots, 𝒆 _ {r-1}]$, vanishing of $a _ {j r}$ for all $j \ge r$ would place column $r$ inside $\mathop{\mathrm{span}}\nolimits\lbrace 𝒆 _ {1}, \dots, 𝒆 _ {r-1}\rbrace$, contradicting $\mathop{\mathrm{rank}}\nolimits(𝑬𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨) = k$.

**Note.** The paragraph immediately following the loop explains how each step reduces column $r$ to the $r$-th unit vector without altering previous columns, complementing the row-operation invariance explanation in the statement. Section A.18 Solving Linear Systems. Source passage: Appendix_A/Appendix_A.md, lines 842-867; proof lines 869-869; manuscript p. 972-973.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
