[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.2 complex vectors matrices and conjugate transpose)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.1 matrix transpose)

**Statement.**
Scalars, vectors and matrices may contain real or complex numbers as entries. (However, most econometric applications exclusively use real matrices.) If all elements of a vector $𝒙$ are real we say that $𝒙$ is a real vector, and similarly for matrices.

Recall that a complex number can be written as $x=a+b \mathrm{i}$ where where $\mathrm{i}=\sqrt{-1}$ and $a$ and $b$ are real numbers. Similarly, a vector with complex elements can be written as $𝒙=𝒂+𝒃 \mathrm{i}$ where $𝒂$ and $𝒃$ are real vectors, and a matrix with complex elements can be written as $𝑿=𝑨+𝑩 \mathrm{i}$ where $𝑨$ and $𝑩$ are real matrices.

Recall that the complex conjugate of $x=a+b \mathrm{i}$ is $x^{\ast}=a-b \mathrm{i}$. For matrices, the analogous concept is the conjugate transpose. The conjugate transpose of $𝑿=𝑨+𝑩 \mathrm{i}$ is $𝑿^{\ast}=𝑨^{\prime}-𝑩^{\prime} \mathrm{i}$. It is obtained by taking the transpose and taking the complex conjugate of each element.

**Note (addendum).** Mathematical completion: For $𝑿 = (x _ {ij}) \in ℂ^{k \times r}$, the conjugate transpose (`Matrix.conjTranspose` in `Mathlib`) has $(j, i)$ entry $(𝑿^{\ast}) _ {ji} = x _ {ij}^{\ast}$, satisfies $(𝑿^{\ast})^{\ast} = 𝑿$, $(𝑿 + 𝒀)^{\ast} = 𝑿^{\ast} + 𝒀^{\ast}$, $(c𝑿)^{\ast} = c^{\ast}𝑿^{\ast}$ for $c \in ℂ$, and $(𝑿𝒀)^{\ast} = 𝒀^{\ast}𝑿^{\ast}$ for conformable $𝒀 \in ℂ^{r \times s}$, and reduces to the ordinary transpose $𝑿^{\prime}$ if and only if $𝑿$ is real. On $ℂ^{k}$, inner products, lengths, and orthogonality must use the Hermitian form $\langle 𝒙, 𝒚 \rangle := 𝒙^{\ast}𝒚 = \sum _ {j=1}^{k} x _ {j}^{\ast}y _ {j}$ (with $\Vert 𝒙\Vert _ {2}^{2} = 𝒙^{\ast}𝒙 = \sum _ {j=1}^{k} \vert x _ {j}\vert^{2} \gt 0$ for $𝒙 \ne 𝟎$) rather than the unbarred bilinear form $𝒙^{\prime}𝒙$, which can vanish on non-zero complex vectors (e.g., $𝒙 = (1, \mathrm{i})^{\prime}$ gives $𝒙^{\prime}𝒙 = 1 + \mathrm{i}^{2} = 0$ whereas $𝒙^{\ast}𝒙 = 2$; Horn and Johnson (2012, Section 0.2.5)).

**Note.** Section A.2 Complex Matrices. Source passage: Appendix_A/Appendix_A.md, lines 112-116; manuscript p. 959.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
