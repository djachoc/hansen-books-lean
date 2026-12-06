[Econometrics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.21 clustered school standard errors)

**Depends on:** Example (4.21 Kenyan school tracking), Definition (4.21 cluster-robust covariance estimator), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Definition 4.2

**Statement.**
To illustrate in the context of the Kenyan schooling example we present the regression of student test scores on the school-level tracking dummy with two standard errors displayed. The first (in parenthesis) is the conventional robust standard error. The second [in square brackets] is the clustered standard error (4.55)-(4.56) where clustering is at the level of the school.

$$
    \begin{array}{rcccl}\mathit{TestScore} _ {i g}=- & 0.071 & + & 0.138 & \mathit{Tracking} _ {g}+e _ {i g}. \cr & (0.019) & & (0.026) & \cr & [0.054] & & [0.078] & \end{array} \qquad (4.60)
$$

We can see that the cluster-robust standard errors are roughly three times the conventional robust standard errors. Consequently, confidence intervals for the coefficients are greatly affected by the choice.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{\beta}}=a _ {n}\left(𝑿^{\prime} 𝑿\right)^{-1} \widehat{\Omega} _ {n}\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.55)
$$

$$
    a _ {n}=\left(\frac{n-1}{n-k}\right)\left(\frac{G}{G-1}\right) . \qquad (4.56)
$$

**Note (addendum).** Mathematical completion: In (4.60), the ratios of school-clustered to conventional heteroskedasticity-robust standard errors are ${0.078}/0.026 = 3.000$ on $\mathit{Tracking} _ {g}$ and ${0.054}/0.019 = 2.842$ on the intercept (corresponding to variance inflation ratios of ${9.00}$ and ${8.08}$); inverting the Moulton factor $1 + \rho(\bar{n} - 1) \approx 9.0$ at $\bar{n} \approx 48$ (`Result (4.21 Moulton variance formula)`) implies an intra-school residual correlation of $\widehat{\rho} \approx 8/47 \approx 0.17$.

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1515-1521; manuscript p. 128.
