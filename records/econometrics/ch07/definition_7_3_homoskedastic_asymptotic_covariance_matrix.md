[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.3 homoskedastic asymptotic covariance matrix)

**Depends on:** Definition (7.2 OLS sample moments)

**Statement.**
In (7.11) we define $𝑽 _ {\beta}^{0}=𝑸 _ {X X}^{-1} \sigma^{2}$ whether (7.10) is true or false.

We call $𝑽 _ {\beta}^{0}$ the **homoskedastic asymptotic covariance matrix**.

**Referenced equations:**

$$
    \begin{aligned}
    \Omega & =𝔼\left[X X^{\prime}\right] 𝔼\left[e^{2}\right]=𝑸 _ {X X} \sigma^{2} \cr
    𝑽 _ {\beta} & =𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1}=𝑸 _ {X X}^{-1} \sigma^{2} \equiv 𝑽 _ {\beta}^{0} . \qquad (7.11)
    \end{aligned}
$$

$$
    \mathop{\mathrm{cov}}\nolimits\left(X X^{\prime}, e^{2}\right)=0 . \qquad (7.10)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $𝑽 _ {\beta}^{0} = 𝑸 _ {XX}^{-1}\sigma^{2}$ requires only `Assumption 7.1` ($𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝑸 _ {XX} \gt 0$, so $\sigma^{2} = 𝔼[e^{2}] \in [0, \infty)$ is finite without fourth-moment assumptions). Because $𝑸 _ {XX}^{-1} \gt 0$, $𝑽 _ {\beta}^{0}$ is symmetric positive semidefinite for $\sigma^{2} \ge 0$ and strictly positive definite if and only if $\sigma^{2} \gt 0$ ($ℙ(e = 0) \lt 1$); when (7.10) fails, $𝑽 _ {\beta} - 𝑽 _ {\beta}^{0}$ may be positive definite, negative definite, or indefinite depending on the sign of $\mathop{\mathrm{cov}}\nolimits(XX', e^{2})$.

**Note.** Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 240-240, 242-242; manuscript p. 167.
