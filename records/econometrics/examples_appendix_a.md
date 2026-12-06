<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_appendix_a.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 3 entries (3 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (A.6 block-diagonal Moore-Penrose generalized inverse)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.6 Moore-Penrose generalized inverse)

**Statement.**
For example, if

$$
    𝑨=\left[\begin{array}{cc}
    𝑨 _ {11} & 𝟎 \cr
    𝟎 & 𝟎
    \end{array}\right]
$$

and $𝑨 _ {11}^{-1}$ exists then

$$
    𝑨^{-}=\left[\begin{array}{cc}
    𝑨 _ {11}^{-1} & 𝟎 \cr
    𝟎 & 𝟎
    \end{array}\right] .
$$

**Note (addendum).** Mathematical completion: For rectangular $𝑨 = \bigl[\substack{𝑨 _ {11}\cr 𝟎 _ {(k-m) \times m}}\mkern4mu \substack{𝟎 _ {m \times (r-m)}\cr 𝟎 _ {(k-m) \times (r-m)}}\bigr] \in ℝ^{k \times r}$ with nonsingular $𝑨 _ {11} \in ℝ^{m \times m}$ ($1 \le m \le \min(k, r){}$), the off-diagonal zero blocks of $𝑨^{-} \in ℝ^{r \times k}$ have transposed dimensions $𝑨^{-} = \bigl[\substack{𝑨 _ {11}^{-1}\cr 𝟎 _ {(r-m) \times m}}\mkern4mu \substack{𝟎 _ {m \times (k-m)}\cr 𝟎 _ {(r-m) \times (k-m)}}\bigr]$. Verification of all four conditions in `Definition (A.6 Moore-Penrose generalized inverse)`: $𝑨𝑨^{-} = \mathop{\mathrm{diag}}\nolimits(𝑰 _ {m}, 𝟎 _ {(k-m)\times(k-m)})$ (symmetric), $𝑨^{-}𝑨 = \mathop{\mathrm{diag}}\nolimits(𝑰 _ {m}, 𝟎 _ {(r-m)\times(r-m)})$ (symmetric), $𝑨𝑨^{-}𝑨 = 𝑨$, and $𝑨^{-}𝑨𝑨^{-} = 𝑨^{-}$, so uniqueness of the Moore–Penrose inverse yields the formula.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 349-365; manuscript p. 962.

---

### Example (A.8 determinant of a 2 by 2 matrix)

**Depends on:** Definition (A.8 determinant)

**Statement.**
For example, if $𝑨$ is ${2 \times 2}$ then the two permutations of $(1,2)$ are $(1,2)$ and $(2,1)$ for which $\varepsilon _ {(1,2)}=1$ and $\varepsilon _ {(2,1)}=-1$. Thus

$$
    \begin{aligned}
    \mathop{\mathrm{det}}\nolimits 𝑨 & =\varepsilon _ {(1,2)} a _ {11} a _ {22}+\varepsilon _ {(2,1)} a _ {21} a _ {12} \cr
    & =a _ {11} a _ {22}-a _ {12} a _ {21} .
    \end{aligned}
$$

**Note.** Section A.8 Determinant. Source passage: Appendix_A/Appendix_A.md, lines 393-400; manuscript p. 963.

---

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
