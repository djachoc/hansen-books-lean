[Econometrics: records](../README.md) / [`ch03`](README.md)

### Procedure (3.23 numerical least squares computation)

**Depends on:** Theorem 3.2

**Statement.**
To obtain the least squares estimate $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right)$ we need to either invert $𝑿^{\prime} 𝑿$ or solve a system of equations. To be specific, let $𝑨=𝑿^{\prime} 𝑿$ and $𝒄=𝑿^{\prime} 𝒀$ so that the least squares estimate can be written as either the solution to

$$
    𝑨 \widehat{\beta}=𝒄 \qquad (3.50)
$$

or as

$$
    \widehat{\beta}=𝑨^{-1} 𝒄 . \qquad (3.51)
$$

The equations (3.50) and (3.51) are algebraically identical but they suggest two distinct numerical approaches to obtain $\widehat{\beta}$. (3.50) suggests solving a system of $k$ equations. (3.51) suggests finding $𝑨^{-1}$ and then multiplying by $𝒄$. While the two expressions are algebraically identical the implied numerical approaches are different.

In a nutshell, solving the system of equations (3.50) is numerically preferred to the matrix inversion problem (3.51). Directly solving (3.50) is faster and produces a solution with a higher degree of numerical accuracy. Thus (3.50) is generally recommended over (3.51). However, in most practical applications the choice will not make any practical difference. Contexts where the choice may make a difference is when the matrix $𝑨$ is ill-conditioned (to be discussed in Section 3.24) or of extremely high dimension.

Numerical methods to solve the system of equations (3.50) and calculate $𝑨^{-1}$ are discussed in Sections A.18 and A.19, respectively.

Statistical packages use a variety of matrix methods to solve (3.50). Stata uses the sweep algorithm which is a variant of the Gauss-Jordan algorithm discussed in Section A.18. (For the sweep algorithm see Goodnight (1979).) In R, `solve(A,b)` uses the QR decomposition. In MATLAB, `A\b` uses the Cholesky decomposition when $𝑨$ is positive definite and the QR decomposition otherwise.

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, so $𝑨 = 𝑿^{\prime}𝑿 \gt 0$. (1) *Arithmetic complexity*: After forming $𝑨 = 𝑿^{\prime}𝑿$ ($n k^{2}$ flops), solving $𝑨\widehat{\beta} = 𝒄$ via Cholesky factorization $𝑨 = 𝑳𝑳^{\prime}$ (`Procedure (A.18 Cholesky solution method for positive definite linear systems)`) takes $\frac{1}{3}k^{3} + O(k^{2})$ flops, whereas forming $𝑨^{-1}$ explicitly (`Procedure (A.19 algorithmic matrix inversion)`) takes $k^{3} + O(k^{2})$ flops (three times the cubic solve cost) and has larger forward/backward rounding error bounds. (2) *Normal equations vs direct thin QR on* $𝑿$: Note that R's `solve(A, b)` uses LU factorization with partial pivoting on $𝑨$ (whereas R's `lm` and `qr.solve(X, Y)` apply Householder QR directly to $𝑿$). Forming the cross-product $𝑨 = 𝑿^{\prime}𝑿$ **squares** the spectral condition number, $\kappa _ {2}(𝑿^{\prime}𝑿) = (\sigma _ {1}(𝑿)/\sigma _ {k}(𝑿))^{2} = \kappa _ {2}(𝑿)^{2}$ (`Definition (A.12 singular values)`; Horn and Johnson (2012, Section 5.8)), whereas thin Householder QR $𝑿 = 𝑸𝑹$ ($𝑸^{\prime}𝑸 = 𝑰 _ {k}$, solving $𝑹\widehat{\beta} = 𝑸^{\prime}𝒀$; `Result (A.17 existence of the QR decomposition)`) avoids squaring $\kappa _ {2}(𝑿)$ and remains accurate when $10^{8} \lesssim \kappa _ {2}(𝑿) \ll 10^{16}$ in IEEE-754 double precision.

**Note.** The manuscript compares solving the normal equations directly with computing the inverse and multiplying. Section 3.23 Numerical Computation. Source passage: Ch_03/Ch_03.md, lines 1240-1258; manuscript p. 87-88.

**Note (references).** (1) Goodnight, James H. (1979): “A tutorial on the SWEEP operator,” *The American Statistician*, 33, 149-158. · [DOI 10.1080/00031305.1979.10482685](https://doi.org/10.1080/00031305.1979.10482685) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
