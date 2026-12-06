[Econometrics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.12

**Depends on:** Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.12** Cholesky factorization

(a) Derive the Cholesky decomposition of the covariance matrix

$$
    \left[\begin{array}{cc}\sigma _ {1}^{2} & \rho \sigma _ {1} \sigma _ {2} \cr \rho \sigma _ {1} \sigma _ {2} & \sigma _ {1}^{2}\end{array}\right] .
$$

(b) Write the answer for the correlation matrix (the special case $\sigma _ {1}^{2}=1$ and $\sigma _ {2}^{2}=1$ ).
(c) Find an upper triangular decomposition for the correlation matrix. That is, an upper-triangular matrix $R$ which satisfies

$$
    R R^{\prime}=\left[\begin{array}{cc}1 & \rho \cr \rho & 1\end{array}\right] .
$$

(d) Suppose

$$
    \Theta _ {h}=\left[\begin{array}{ll}1 & 0 \cr 1 & 1\end{array}\right], \sigma _ {1}^{2}=1 ,
$$

and $\sigma _ {2}^{2}=1$, and $\rho=0.8$. Find the orthogonalized impulse response OIRF(h) using the Cholesky decomposition.
(e) Suppose that the ordering of the variables is reversed. This is equivalent to using the upper triangular decomposition from part (c). Calculate the orthogonalized impulse response OIRF(h).
(f) Compare the two orthogonalized impulse responses.

**Referenced equations:**

$$
    𝑩=\mathop{\mathrm{chol}}\nolimits(\Sigma) . \qquad (15.16)
$$

**Note (printed slip).** In part (a), the $(2, 2)$ entry of the covariance matrix prints $\sigma _ 1^2$; read $\sigma _ 2^2$ (consistent with the off-diagonal covariance $\rho \sigma _ 1 \sigma _ 2$ and with part (b), which specializes to $\sigma _ 1^2 = 1$ and $\sigma _ 2^2 = 1$).

**Note (addendum).** Mathematical completion (problem hypotheses): In parts (a)-(c), assume $\sigma _ 1 \gt 0$, $\sigma _ 2 \gt 0$, and ${\vert\rho\vert \lt 1}$ so the covariance and correlation matrices are strictly positive definite (`Definition (A.16 Cholesky decomposition)`), and require nonnegative (hence strictly positive) diagonal entries on the upper-triangular matrix $R$ in part (c) so $R$ is uniquely determined without column sign ambiguity.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1313-1320; manuscript p. 546.
