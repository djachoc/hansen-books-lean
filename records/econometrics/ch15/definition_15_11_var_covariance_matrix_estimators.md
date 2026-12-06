[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.11 VAR covariance matrix estimators)

**Depends on:** Definition (15.8 VAR multivariate regression notation), Definition (15.9 VAR least squares estimator), Definition (15.10 vectorized VAR coefficient notation)

**Statement.**
The classic homoskedastic estimator of the covariance matrix for $\widehat{a}$ equals

$$
    \widehat{𝑽} _ {\widehat{a}}^{0}=\widehat{\Sigma} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (15.9)
$$

Estimators adjusted for degree-of-freedom can also be used though there is no established finite-sample justification. This variance estimator is appropriate under the assumption that the conditional expectation is correctly specified as a VAR(p) and the innovations are conditionally homoskedastic.

The heteroskedasticity-robust estimator equals

$$
    \widehat{𝑽} _ {\widehat{a}}=\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right)\left(\sum _ {t=1}^{n}\left(\widehat{e} _ {t} \widehat{e} _ {t}^{\prime} \otimes X _ {t} X _ {t}^{\prime}\right)\right)\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) . \qquad (15.10)
$$

This variance estimator is appropriate under the assumption that the conditional expectation is correctly specified as a VAR(p) but does not require that the innovations are conditionally homoskedastic.

The Newey-West estimator equals

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{a}} & =\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \widehat{\Omega} _ {M}\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \cr
    \widehat{\Omega} _ {M} & =\sum _ {\ell=-M}^{M} w _ {\ell} \sum _ {1 \leq t-\ell \leq n}\left(\widehat{e} _ {t-\ell} \otimes X _ {t-\ell}\right)\left(\widehat{e} _ {t}^{\prime} \otimes X _ {t}^{\prime}\right) \cr
    w _ {\ell} & =1-\frac{\vert\ell\vert}{M+1} .
    \end{aligned}
    \qquad (15.11)
$$

The number $M$ is called the lag truncation number. An unweighted version sets $w _ {\ell}=1$. The Newey-West estimator does not require that the VAR(p) is correctly specified.

**Referenced equations:**

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t} \widehat{e} _ {t}^{\prime} . \qquad (15.8)
$$

**Note (printed slip).** In equations (15.10) and (15.11), the outer Kronecker factors print $𝑰 _ n \otimes (𝑿^{\prime} 𝑿)^{-1}$; read $𝑰 _ m \otimes (𝑿^{\prime} 𝑿)^{-1}$ so the matrices have dimension $m(mp + 1) \times m(mp + 1)$ and conform with the middle factor.

**Note (printed slip).** In equation (15.11), the inner sum of $\widehat{\Omega} _ M$ is indexed over $1 \leq t - \ell \leq n$; both $1 \leq t \leq n$ and $1 \leq t - \ell \leq n$ are needed so that both $(\widehat{e} _ t, X _ t)$ and $(\widehat{e} _ {t-\ell}, X _ {t-\ell})$ lie in the sample.

**Note (addendum).** Mathematical completion: Note the sample-size scaling: with $𝑿^{\prime}𝑿 = \sum _ {t=1}^n X _ t X _ t^{\prime} = n\widehat{𝑸}$, all three formulas (15.9)-(15.11) estimate the finite-sample variance of $\widehat{a}$ so that $n\widehat{𝑽} _ {\widehat{a}} \xrightarrow{p} 𝑽$ for the asymptotic covariance $𝑽$ in `Theorem 15.10` and `Theorem 15.11` (provided $𝑿^{\prime}𝑿 \gt 0$, and with $𝑰 _ m$ replacing the misprinted $𝑰 _ n$ in (15.10)-(15.11)). All three estimators are guaranteed symmetric positive semidefinite in every finite sample: for (15.9), $\widehat{\Sigma} \ge 0$ and $(𝑿^{\prime}𝑿)^{-1} \gt 0$ imply $\widehat{\Sigma} \otimes (𝑿^{\prime}𝑿)^{-1} \ge 0$; for (15.10), $\sum _ {t=1}^n (\widehat{e} _ t \otimes X _ t)(\widehat{e} _ t \otimes X _ t)^{\prime} \ge 0$; and for the Bartlett-weighted Newey-West matrix $\widehat{\Omega} _ M$ in (15.11) (summing over $1 \le t, t - \ell \le n$ with $0 \le M \lt n$), writing $\widehat{u} _ t := \widehat{e} _ t \otimes X _ t$ and using $1 - \frac{\vert\ell\vert}{M+1} = \frac{1}{2\pi(M+1)}\int _ {-\pi}^{\pi} \vert\sum _ {r=0}^M e^{-ir\omega}\vert^2 e^{i\ell\omega}\thinspace d\omega$ gives $c^{\prime}\widehat{\Omega} _ M c = \frac{1}{2\pi(M+1)}\int _ {-\pi}^{\pi} \big\vert\sum _ {r=0}^M e^{-ir\omega}\big\vert^2\thinspace\big\vert\sum _ {t=1}^n (c^{\prime}\widehat{u} _ t)e^{it\omega}\big\vert^2\thinspace d\omega \ge 0$ for all $c \in ℝ^{m(mp+1)}$, whereas the unweighted ($w _ {\ell} = 1$, $M \ge 1$) estimator can have negative eigenvalues in finite samples. Consistency $n\widehat{𝑽} _ {\widehat{a}} \xrightarrow{p} 𝑽$ holds for (15.10) under `Theorem 15.10` (`Theorem 14.9`), and for (15.11) under the hypotheses of `Theorem 15.11` plus $\sum _ {\ell=1}^{\infty}\alpha(\ell)^{1/2 - 4/r} \lt \infty$ (so $r \gt 8$), when $M = M _ n \to \infty$ with $M _ n^3/n = O(1)$ (`Theorem 14.34`; a stronger moment condition does not deliver this mixing condition); for bootstrap inference under conditional heteroskedasticity, the recursive wild bootstrap of Gonçalves and Kilian (2004, Theorem 3.1) remains valid whereas the standard i.i.d. residual bootstrap fails.

**Note.** Here $𝑿$ is the $n \times (mp + 1)$ stacked regressor matrix with rows $X _ t^{\prime}$. Stata's `var` command reports only homoskedastic standard errors from (15.9). Section 15.11 Covariance Matrix Estimation. Source passage: Ch_15/Ch_15.md, lines 414-441; manuscript p. 520-521.

**Note (references).** (1) Gonçalves, Sílvia and Lutz Kilian (2004): “Bootstrapping autoregressions with conditional heteroskedasticity of unknown form,” *Journal of Econometrics*, 123, 89-120. · [DOI 10.1016/j.jeconom.2003.10.030](https://doi.org/10.1016/j.jeconom.2003.10.030)
