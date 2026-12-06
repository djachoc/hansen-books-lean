[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.6 homoskedastic plug-in covariance estimator)

**Depends on:** Definition (7.3 homoskedastic asymptotic covariance matrix), Definition (7.5 error variance estimators), Definition (7.2 OLS sample moments)

**Statement.**
The standard moment estimator of $𝑸 _ {X X}$ is $\widehat{𝑸} _ {X X}$ defined in (7.1) and thus an estimator for $𝑸 _ {X X}^{-1}$ is $\widehat{𝑸} _ {X X}^{-1}$. The standard estimator of $\sigma^{2}$ is the unbiased estimator $s^{2}$ defined in (4.31). Thus a natural plug-in estimator for $𝑽 _ {\beta}^{0}=𝑸 _ {X X}^{-1} \sigma^{2}$ is $\widehat{𝑽} _ {\beta}^{0}=\widehat{𝑸} _ {X X}^{-1} s^{2}$.

**Referenced equations:**

$$
    \widehat{𝑸} _ {X X}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X X^{\prime}\right]=𝑸 _ {X X} \qquad (7.1)
$$

$$
    s^{2}=\frac{1}{n-k} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} . \qquad (4.31)
$$

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of $\widehat{𝑽} _ {\beta}^{0} = \widehat{𝑸} _ {XX}^{-1}s^{2}$ requires $n \gt k$ (so $s^{2}$ in (4.31) has positive denominator $n - k \ge 1$) and $\det\widehat{𝑸} _ {XX} \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, holding w.p.a. 1 under `Assumption 7.1`); on this event, $\widehat{𝑸} _ {XX}^{-1} \gt 0$ and $s^{2} \ge 0$ ensure $\widehat{𝑽} _ {\beta}^{0} \ge 0$ is symmetric positive semidefinite, and strictly positive definite if and only if $\widehat{𝒆} \ne 0$.

**Note.** Section 7.6 Homoskedastic Covariance Matrix Estimation. Source passage: Ch_07/Ch_07.md, lines 422-422; manuscript p. 171.
