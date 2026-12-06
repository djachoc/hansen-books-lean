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
\boldsymbol{A}=\left[\begin{array}{cc}
\boldsymbol{A}_{11} & \mathbf{0} \\
\mathbf{0} & \mathbf{0}
\end{array}\right]
$$

and $\boldsymbol{A}_{11}^{-1}$ exists then

$$
\boldsymbol{A}^{-}=\left[\begin{array}{cc}
\boldsymbol{A}_{11}^{-1} & \mathbf{0} \\
\mathbf{0} & \mathbf{0}
\end{array}\right] .
$$

**Note (addendum).** Mathematical completion: For rectangular $\boldsymbol{A} = \bigl[\begin{smallmatrix}\boldsymbol{A}_{11} & \boldsymbol{0}_{m \times (r-m)}\\ \boldsymbol{0}_{(k-m) \times m} & \boldsymbol{0}_{(k-m) \times (r-m)}\end{smallmatrix}\bigr] \in \mathbb{R}^{k \times r}$ with nonsingular $\boldsymbol{A}_{11} \in \mathbb{R}^{m \times m}$ ($1 \le m \le \min(k, r)$), the off-diagonal zero blocks of $\boldsymbol{A}^{-} \in \mathbb{R}^{r \times k}$ have transposed dimensions $\boldsymbol{A}^{-} = \bigl[\begin{smallmatrix}\boldsymbol{A}_{11}^{-1} & \boldsymbol{0}_{m \times (k-m)}\\ \boldsymbol{0}_{(r-m) \times m} & \boldsymbol{0}_{(r-m) \times (k-m)}\end{smallmatrix}\bigr]$. Verification of all four conditions in `Definition (A.6 Moore-Penrose generalized inverse)`: $\boldsymbol{AA}^{-} = \operatorname{diag}(\boldsymbol{I}_{m}, \boldsymbol{0}_{(k-m)\times(k-m)})$ (symmetric), $\boldsymbol{A}^{-}\boldsymbol{A} = \operatorname{diag}(\boldsymbol{I}_{m}, \boldsymbol{0}_{(r-m)\times(r-m)})$ (symmetric), $\boldsymbol{AA}^{-}\boldsymbol{A} = \boldsymbol{A}$, and $\boldsymbol{A}^{-}\boldsymbol{AA}^{-} = \boldsymbol{A}^{-}$, so uniqueness of the Moore–Penrose inverse yields the formula.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 349-365; manuscript p. 962.

---

### Example (A.8 determinant of a 2 by 2 matrix)

**Depends on:** Definition (A.8 determinant)

**Statement.**
For example, if $\boldsymbol{A}$ is $2 \times 2$ then the two permutations of $(1,2)$ are $(1,2)$ and $(2,1)$ for which $\varepsilon_{(1,2)}=1$ and $\varepsilon_{(2,1)}=-1$. Thus

$$
\begin{aligned}
\operatorname{det} \boldsymbol{A} & =\varepsilon_{(1,2)} a_{11} a_{22}+\varepsilon_{(2,1)} a_{21} a_{12} \\
& =a_{11} a_{22}-a_{12} a_{21} .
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
A_{11} & A_{21} & A_{31} \\
A_{21} & A_{22} & A_{32} \\
A_{31} & A_{32} & A_{33}
\end{array}\right] } & =\boldsymbol{A}=\boldsymbol{L} \boldsymbol{L}^{\prime}=\left[\begin{array}{ccc}
L_{11} & 0 & 0 \\
L_{21} & L_{22} & 0 \\
L_{31} & L_{32} & L_{33}
\end{array}\right]\left[\begin{array}{ccc}
L_{11} & L_{21} & L_{31} \\
0 & L_{22} & L_{32} \\
0 & 0 & L_{33}
\end{array}\right] \\
& =\left[\begin{array}{ccc}
L_{11}^{2} & L_{11} L_{21} & L_{11} L_{31} \\
L_{11} L_{21} & L_{21}^{2}+L_{22}^{2} & L_{31} L_{21}+L_{32} L_{22} \\
L_{11} L_{31} & L_{31} L_{21}+L_{32} L_{22} & L_{31}^{2}+L_{32}^{2}+L_{33}^{2}
\end{array}\right] .
\end{aligned}
$$

There are six equations, six knowns (the elements of $\boldsymbol{A}$ ), and six unknowns (the elements of $\boldsymbol{L}$ ). We can solve for the latter by starting with the first column, moving from top to bottom. The first element has the simple solution $L_{11}=\sqrt{A_{11}}$. This has a real solution because $A_{11}>0$. Moving down, because $L_{11}$ is known, for the entries beneath $L_{11}$ we solve and find

$$
\begin{aligned}
& L_{21}=\frac{A_{21}}{L_{11}}=\frac{A_{21}}{\sqrt{A_{11}}} \\
& L_{31}=\frac{A_{31}}{L_{11}}=\frac{A_{31}}{\sqrt{A_{11}}} .
\end{aligned}
$$

Next we move to the second column. We observe that $L_{21}$ is known. Then we solve for $L_{22}$

$$
L_{22}=\sqrt{A_{22}-L_{21}^{2}}=\sqrt{A_{22}-\frac{A_{21}^{2}}{A_{11}}} .
$$

This has a real solution because $\boldsymbol{A}>0$. Then because $L_{22}$ is known we can move down the column to find

$$
L_{32}=\frac{A_{32}-L_{31} L_{21}}{L_{22}}=\frac{A_{32}-\frac{A_{31} A_{21}}{A_{11}}}{\sqrt{A_{22}-\frac{A_{21}^{2}}{A_{11}}}} .
$$

Finally we take the third column. All elements except $L_{33}$ are known. So we solve to find

$$
L_{33}=\sqrt{A_{33}-L_{31}^{2}-L_{32}^{2}}=\sqrt{A_{33}-\frac{A_{31}^{2}}{A_{11}}-\frac{\left(A_{32}-\frac{A_{31} A_{21}}{A_{11}}\right)^{2}}{A_{22}-\frac{A_{21}^{2}}{A_{11}}}} .
$$

**Note (addendum).** Mathematical completion: Note that the opening display writes the upper-triangular entries of $\boldsymbol{A}$ as $A_{21}, A_{31}, A_{32}$ by invoking symmetry $\boldsymbol{A} = \boldsymbol{A}^{\prime}$, and uniqueness at each diagonal step relies on selecting the strictly positive square root $L_{ii} > 0$ (`Definition (A.16 Cholesky decomposition)`). Explicit positivity of all three radicands from $\boldsymbol{A} > 0$ via leading principal minors $\Delta_{1} := A_{11}$, $\Delta_{2} := \operatorname{det}(\boldsymbol{A}_{1:2,1:2}) = A_{11}A_{22} - A_{21}^{2}$, and $\Delta_{3} := \operatorname{det}(\boldsymbol{A})$ (all $> 0$ by `Theorem A.4` item 2 and `Theorem A.2` item 1; Horn and Johnson (2012, Corollary 7.1.5)): $L_{11}^{2} = \Delta_{1} > 0$, $L_{22}^{2} = A_{22} - A_{21}^{2}/A_{11} = \Delta_{2}/\Delta_{1} > 0$, and—by item 5 of `Theorem A.1` applied to the $(2+1) \times (2+1)$ partition of $\boldsymbol{A}$—$L_{33}^{2} = A_{33} - (A_{31}, A_{32})\boldsymbol{A}_{1:2,1:2}^{-1}(A_{31}, A_{32})^{\prime} = \Delta_{3}/\Delta_{2} > 0$.

**Note.** Section A.16 Cholesky Decomposition. Source passage: Appendix_A/Appendix_A.md, lines 753-803; manuscript p. 971.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
