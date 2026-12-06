[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Definition (9.11 matrix square root)

**Depends on:** none

**Statement.**
The matrix $𝑨^{1 / 2}$ is called a matrix square root of $𝑨$ and is defined as a solution to $𝑨^{1 / 2} 𝑨^{1 / 2 \prime}=𝑨$.

**Note (addendum).** Mathematical completion: A real matrix $𝑨 \in ℝ^{k \times k}$ admits a real factor $𝑩 = 𝑨^{1/2} \in ℝ^{k \times k}$ solving $𝑩𝑩' = 𝑨$ if and only if $𝑨$ is symmetric positive semidefinite ($𝑨' = 𝑨$ and $x'𝑨x = \Vert 𝑩'x\Vert^{2} \ge 0$ for all $x \in ℝ^{k}$; Horn and Johnson (2012, Theorem 7.2.7); cf. `hansen_2022_econometrics :: Definition (A.13 matrix square root)`, `hansen_2022_econometrics :: Theorem A.2`, and `hansen_2022_econometrics :: Theorem A.4`). The factor $𝑩$ is determined only up to right-multiplication by an orthogonal matrix $𝑼 \in O(k)$ ($(𝑩𝑼)(𝑩𝑼)' = 𝑩𝑩' = 𝑨$): requiring $𝑨^{1/2}$ to be symmetric positive semidefinite singles out the *unique* spectral square root $𝑨 _ {\mathrm{sym}}^{1/2} = 𝑸\boldsymbol{\Lambda}^{1/2}𝑸'$ (Horn and Johnson (2012, Theorem 7.2.6), where $𝑨 = 𝑸\boldsymbol{\Lambda}𝑸'$ with $𝑸'𝑸 = 𝑰 _ {k}$ and $\boldsymbol{\Lambda} = \mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, \dots, \lambda _ {k}) \ge 0$), whereas requiring lower triangularity with positive diagonal when $𝑨 \gt 0$ singles out the unique Cholesky factor (Horn and Johnson (2012, Corollary 7.2.9)). When $𝑨 \gt 0$, every square root $𝑩$ is nonsingular and $𝑨^{-1/2} := 𝑩^{-1}$ satisfies $𝑨^{-1/2}𝑨(𝑨^{-1/2})' = 𝑰 _ {k}$ and $(𝑨^{-1/2})'𝑨^{-1/2} = 𝑨^{-1}$, while $(𝑨^{-1/2})' = 𝑨^{-1/2}$ holds specifically for $𝑨 _ {\mathrm{sym}}^{1/2}$.

**Note.** The definition occurs inside the proof of Theorem 9.3. Section 9.11 Technical Proofs. Source passage: Ch_09/Ch_09.md, lines 477-477; manuscript p. 188.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
