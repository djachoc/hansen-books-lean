[Econometrics: records](../README.md) / [`examples_appendix_a`](README.md)

### Example (A.16 Cholesky decomposition for k equal 3)

**Depends on:** Definition (A.16 Cholesky decomposition)

**Statement.**
Proofs of uniqueness of the Cholesky decomposition (as well as computation) are algorithmic. Here are the details for the case $k=3$. Write out

$$
    \begin{aligned}
    {\left[\begin{array}{lll}
    A _ {11} & A _ {21} & A _ {31} \cr
    A _ {21} & A _ {22} & A _ {32} \cr
    A _ {31} & A _ {32} & A _ {33}
    \end{array}\right] } & =𝑨=𝑳 𝑳^{\prime}=\left[\begin{array}{ccc}
    L _ {11} & 0 & 0 \cr
    L _ {21} & L _ {22} & 0 \cr
    L _ {31} & L _ {32} & L _ {33}
    \end{array}\right]\left[\begin{array}{ccc}
    L _ {11} & L _ {21} & L _ {31} \cr
    0 & L _ {22} & L _ {32} \cr
    0 & 0 & L _ {33}
    \end{array}\right] \cr
    & =\left[\begin{array}{ccc}
    L _ {11}^{2} & L _ {11} L _ {21} & L _ {11} L _ {31} \cr
    L _ {11} L _ {21} & L _ {21}^{2}+L _ {22}^{2} & L _ {31} L _ {21}+L _ {32} L _ {22} \cr
    L _ {11} L _ {31} & L _ {31} L _ {21}+L _ {32} L _ {22} & L _ {31}^{2}+L _ {32}^{2}+L _ {33}^{2}
    \end{array}\right] .
    \end{aligned}
$$

There are six equations, six knowns (the elements of $𝑨$ ), and six unknowns (the elements of $𝑳$ ). We can solve for the latter by starting with the first column, moving from top to bottom. The first element has the simple solution $L _ {11}=\sqrt{A _ {11}}$. This has a real solution because $A _ {11}\gt0$. Moving down, because $L _ {11}$ is known, for the entries beneath $L _ {11}$ we solve and find

$$
    \begin{aligned}
    & L _ {21}=\frac{A _ {21}}{L _ {11}}=\frac{A _ {21}}{\sqrt{A _ {11}}} \cr
    & L _ {31}=\frac{A _ {31}}{L _ {11}}=\frac{A _ {31}}{\sqrt{A _ {11}}} .
    \end{aligned}
$$

Next we move to the second column. We observe that $L _ {21}$ is known. Then we solve for $L _ {22}$

$$
    L _ {22}=\sqrt{A _ {22}-L _ {21}^{2}}=\sqrt{A _ {22}-\frac{A _ {21}^{2}}{A _ {11}}} .
$$

This has a real solution because $𝑨\gt0$. Then because $L _ {22}$ is known we can move down the column to find

$$
    L _ {32}=\frac{A _ {32}-L _ {31} L _ {21}}{L _ {22}}=\frac{A _ {32}-\frac{A _ {31} A _ {21}}{A _ {11}}}{\sqrt{A _ {22}-\frac{A _ {21}^{2}}{A _ {11}}}} .
$$

Finally we take the third column. All elements except $L _ {33}$ are known. So we solve to find

$$
    L _ {33}=\sqrt{A _ {33}-L _ {31}^{2}-L _ {32}^{2}}=\sqrt{A _ {33}-\frac{A _ {31}^{2}}{A _ {11}}-\frac{\left(A _ {32}-\frac{A _ {31} A _ {21}}{A _ {11}}\right)^{2}}{A _ {22}-\frac{A _ {21}^{2}}{A _ {11}}}} .
$$

**Note (addendum).** Mathematical completion: Note that the opening display writes the upper-triangular entries of $𝑨$ as $A _ {21}, A _ {31}, A _ {32}$ by invoking symmetry $𝑨 = 𝑨^{\prime}$, and uniqueness at each diagonal step relies on selecting the strictly positive square root $L _ {ii} \gt 0$ (`Definition (A.16 Cholesky decomposition)`). Explicit positivity of all three radicands from $𝑨 \gt 0$ via leading principal minors $\Delta _ {1} := A _ {11}$, $\Delta _ {2} := \mathop{\mathrm{det}}\nolimits(𝑨 _ {1:2,1:2}) = A _ {11}A _ {22} - A _ {21}^{2}$, and $\Delta _ {3} := \mathop{\mathrm{det}}\nolimits(𝑨)$ (all ${\gt 0}$ by `Theorem A.4` item 2 and `Theorem A.2` item 1; Horn and Johnson (2012, Corollary 7.1.5)): $L _ {11}^{2} = \Delta _ {1} \gt 0$, $L _ {22}^{2} = A _ {22} - A _ {21}^{2}/A _ {11} = \Delta _ {2}/\Delta _ {1} \gt 0$, and—by item 5 of `Theorem A.1` applied to the $(2+1) \times (2+1)$ partition of $𝑨\text{—}L _ {33}^{2} = A _ {33} - (A _ {31}, A _ {32})𝑨 _ {1:2,1:2}^{-1}(A _ {31}, A _ {32})^{\prime} = \Delta _ {3}/\Delta _ {2} \gt 0$.

**Note.** Section A.16 Cholesky Decomposition. Source passage: Appendix_A/Appendix_A.md, lines 753-803; manuscript p. 971.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
