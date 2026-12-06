[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.8 minor cofactor and Laplace expansion)

**Depends on:** Definition (A.8 determinant)

**Statement.**
For a square matrix $𝑨$ the **minor** $M _ {i j}$ of the $i j^{t h}$ element $a _ {i j}$ is the determinant of the matrix obtained by removing the $i^{t h}$ row and $j^{t h}$ column of $𝑨$. The **cofactor** of the $i j^{t h}$ element is $C _ {i j}=(-1)^{i+j} M _ {i j}$. An important representation known as **Laplace's expansion** relates the determinant of $𝑨$ to its cofactors:

$$
    \mathop{\mathrm{det}}\nolimits 𝑨=\sum _ {j=1}^{k} a _ {i j} C _ {i j} .
$$

This holds for all $i=1,,.., k$. This is often presented as a method for computation of a determinant.

**Note (addendum).** Mathematical completion (omitted proof of Laplace's cofactor expansion and alien-cofactor orthogonality): Assume $k \ge 2$ (for $k = 1$, set $M _ {11} := 1$ and $C _ {11} := 1$ so $\mathop{\mathrm{det}}\nolimits[a _ {11}] = a _ {11}C _ {11}$; Horn and Johnson (2012, Section 0.3.1) and Magnus and Neudecker (2019, Section 1.9)). *Proof*: Fix row $i \in \lbrace1, \dots, k\rbrace$ and partition $S _ {k} = \bigsqcup _ {j=1}^{k} \lbrace\pi \in S _ {k} : \pi(i) = j\rbrace$. Every $\pi \in S _ {k}$ with $\pi(i) = j$ corresponds bijectively to a permutation $\sigma \in S _ {k-1}$ mapping the ordered $(k - 1)$-tuple $(1, \dots, \hat{\imath}, \dots, k)$ to $(1, \dots, \hat{\jmath}, \dots, k)$; shifting row $i$ past rows $1, \dots, i - 1$ and value $j$ past $1, \dots, j - 1$ changes the inversion parity by $(i - 1) + (j - 1) \equiv i + j \pmod{2}$, so $\varepsilon _ {\pi} = (-1)^{i+j}\varepsilon _ {\sigma}$ and $\sum _ {\pi : \pi(i)=j} \varepsilon _ {\pi}\prod _ {m=1}^{k} a _ {m,\pi(m)} = a _ {ij}(-1)^{i+j}M _ {ij} = a _ {ij}C _ {ij}$, whose sum over $j = 1, \dots, k$ yields $\mathop{\mathrm{det}}\nolimits 𝑨 = \sum _ {j=1}^{k} a _ {ij}C _ {ij}$ (and symmetrically along column $j$, $\mathop{\mathrm{det}}\nolimits 𝑨 = \sum _ {i=1}^{k} a _ {ij}C _ {ij}$). Moreover, for $\ell \ne i$, $\sum _ {j=1}^{k} a _ {ij}C _ {\ell j}$ is the $\text{row-}\ell$ cofactor expansion of the matrix $\tilde{𝑨}$ formed by replacing row $\ell$ of $𝑨$ with row $i$; because rows $i$ and $\ell$ of $\tilde{𝑨}$ coincide, pairing $\pi \in S _ {k}$ with $\pi^{\prime} := \pi \circ (i\thinspace\ell)$ cancels $\varepsilon _ {\pi^{\prime}} = -\varepsilon _ {\pi}$ in `Definition (A.8 determinant)`, giving $\sum _ {j=1}^{k} a _ {ij}C _ {\ell j} = (\mathop{\mathrm{det}}\nolimits 𝑨)\mathbb{1}\lbrace i = \ell\rbrace$.

**Note.** Defines minors $M _ {i j}$ and cofactors $C _ {i j}=(-1)^{i+j}M _ {i j}$ and states Laplace's cofactor expansion $\mathop{\mathrm{det}}\nolimits 𝑨=\sum _ {j=1}^{k}a _ {ij}C _ {ij}$ along any row $i$. Section A.8 Determinant. Source passage: Appendix_A/Appendix_A.md, lines 402-408; manuscript p. 963.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
