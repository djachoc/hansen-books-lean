[Econometrics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.16 singleton dummy variable)

**Depends on:** Definition (4.16 sparse dummy variables), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Definition (4.11 bias-corrected error variance estimator), Assumption 4.3, Result (4.14 unbiasedness of HC2), Result (4.14 conservativeness of HC3)

**Statement.**
To simplify our analysis, we take the extreme case $n _ {1}=1$. The ideas extend to the case of $n _ {1}\gt1$ but small, though with less dramatic effects.

In the regression model (4.45) we can calculate that the true covariance matrix of the least squares estimator for the coefficients under the simplifying assumption of conditional homoskedasticity is

$$
    𝑽 _ {\widehat{\beta}}=\sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}=\sigma^{2}\left(\begin{array}{cc}
    1 & 1 \cr
    1 & n
    \end{array}\right)^{-1}=\frac{\sigma^{2}}{n-1}\left(\begin{array}{cc}
    n & -1 \cr
    -1 & 1
    \end{array}\right) .
$$

In particular, the variance of the estimator for the coefficient on the dummy variable is

$$
    V _ {\widehat{\beta} _ {1}}=\sigma^{2} \frac{n}{n-1} .
$$

Essentially, the coefficient $\beta _ {1}$ is estimated from a single observation so its variance is roughly unaffected by sample size. An important message is that certain coefficient estimators in the presence of sparse dummy variables will be imprecise, regardless of the sample size. A large sample alone is not sufficient to ensure precise estimation.

Now let's examine the standard HC1 covariance matrix estimator (4.37). The regression has perfect fit for the observation for which $D _ {i}=1$ so the corresponding residual is $\widehat{e} _ {i}=0$. It follows that $D _ {i} \widehat{e} _ {i}=0$ for all $i$ (either $D _ {i}=0$ or $\widehat{e} _ {i}=0$ ). Hence

$$
    \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{e} _ {i}^{2}=\left(\begin{array}{cc}
    0 & 0 \cr
    0 & \sum _ {i=1}^{n} \mkern0mu \widehat{e} _ {i}^{2}
    \end{array}\right)=\left(\begin{array}{cc}
    0 & 0 \cr
    0 & (n-2) s^{2}
    \end{array}\right)
$$

where $s^{2}=(n-2)^{-1} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}$ is the bias-corrected estimator of $\sigma^{2}$. Together we find that

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 1} & =\left(\frac{n}{n-2}\right) \frac{1}{(n-1)^{2}}\left(\begin{array}{cc}
    n & -1 \cr
    -1 & 1
    \end{array}\right)\left(\begin{array}{cc}
    0 & 0 \cr
    0 & (n-2) s^{2}
    \end{array}\right)\left(\begin{array}{cc}
    n & -1 \cr
    -1 & 1
    \end{array}\right) \cr
    & =s^{2} \frac{n}{(n-1)^{2}}\left(\begin{array}{cc}
    1 & -1 \cr
    -1 & 1
    \end{array}\right) .
    \end{aligned}
$$

In particular, the estimator for $V _ {\widehat{\beta} _ {1}}$ is

$$
    \widehat{V} _ {\widehat{\beta} _ {1}}^{\mathrm{HC} 1}=s^{2} \frac{n}{(n-1)^{2}} .
$$

It has expectation

$$
    𝔼\left[\widehat{V} _ {\widehat{\beta} _ {1}}^{\mathrm{HC} 1}\right]=\sigma^{2} \frac{n}{(n-1)^{2}}=\frac{V _ {\widehat{\beta} _ {1}}}{n-1} \lt \lt V _ {\widehat{\beta} _ {1}} .
$$

The variance estimator $\widehat{V} _ {\widehat{\beta} _ {1}}^{\mathrm{HC} 1}$ is extremely biased for $V _ {\widehat{\beta} _ {1}}$. It is too small by a multiple of $n$! The reported variance – and standard error – is misleadingly small. The variance estimate erroneously mis-states the precision of $\widehat{\beta} _ {1}$.

The fact that $\widehat{V} _ {\widehat{\beta} _ {1}}^{\mathrm{HC} 1}$ is biased is unlikely to be noticed by an applied researcher. Nothing in the reported output will alert a researcher to the problem.

Another way to see the issue is to consider the estimator $\widehat{\theta}=\widehat{\beta} _ {1}+\widehat{\beta} _ {2}$ for the sum of the coefficients $\theta=\beta _ {1}+\beta _ {2}$. This estimator has true variance $\sigma^{2}$. The variance estimator, however is $\widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{HC} 1}=0$ ! (It equals the sum of the four elements in $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 1}$ ). Clearly, the estimator "0" is biased for the true value $\sigma^{2}$.

Another insight is to examine the leverage values. The (single) observation with $D _ {i}=1$ has

$$
    h _ {i i}=\frac{1}{n-1}\left(\begin{array}{ll}
    1 & 1
    \end{array}\right)\left(\begin{array}{cc}
    n & -1 \cr
    -1 & 1
    \end{array}\right)\binom{1}{1}=1 .
$$

This is an extreme leverage value.

A possible solution is to replace the biased covariance matrix estimator $\widehat{V} _ {\widehat{\beta} _ {1}}^{\mathrm{HC} 1}$ with the unbiased estimator $\widehat{V} _ {\widehat{\beta} _ {1}}^{\mathrm{HC} 2}$ (unbiased under homoskedasticity) or the conservative estimator $\widehat{V} _ {\widehat{\beta} _ {1}}^{\mathrm{HC} 3}$. Neither approach can be done in the extreme sparse case $n _ {1}=1$ (for $\widehat{V} _ {\widehat{\beta} _ {1}}^{\mathrm{HC} 2}$ and $\widehat{V} _ {\widehat{\beta} _ {1}}^{\mathrm{HC} 3}$ cannot be calculated if $h _ {i i}=1$ for any observation) but applies otherwise. When $h _ {i i}=1$ for an observation then $\widehat{V} _ {\widehat{\beta} _ {1}}^{\mathrm{HC} 2}$ and $\widehat{V} _ {\widehat{\beta} _ {1}}^{\mathrm{HC} 3}$ cannot be calculated. In this case unbiased covariance matrix estimation appears to be impossible.

It is unclear if there is a best practice to avoid this situation. Once possibility is to calculate the maximum leverage value. If it is very large calculate the standard errors using several methods to see if variation occurs.

**Referenced equations:**

$$
    Y=\beta _ {1} D+\beta _ {2}+e . \qquad (4.45)
$$

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 1}=\left(\frac{n}{n-k}\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.37)
$$

**Note (addendum).** Mathematical completion: Assume $n \ge 3$ (so $s^{2} = (n - 2)^{-1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2}$ is well-defined; at $n = 2$, $n - k = 0$) and order observations so $D _ {1} = 1$ and $D _ {2} = \dots = D _ {n} = 0$. Then $\widehat{\beta} _ {2} = \bar{Y} _ {0} := (n - 1)^{-1}\sum _ {i=2}^{n}Y _ {i}$ and $\widehat{\beta} _ {1} = Y _ {1} - \bar{Y} _ {0}$, giving $\widehat{e} _ {1} = Y _ {1} - (\widehat{\beta} _ {1} + \widehat{\beta} _ {2}) = 0$ identically and $\widehat{\theta} = \widehat{\beta} _ {1} + \widehat{\beta} _ {2} = (1, 1)\widehat{\beta} = Y _ {1}$ with true conditional variance $\mathop{\mathrm{var}}\nolimits[Y _ {1} \mid 𝑿] = \sigma _ {1}^{2}$ ($= \sigma^{2}$ under homoskedasticity), whereas $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC1}}$ has rank ${1 \lt 2}$ with null vector $(1, 1)'$ so $\widehat{V} _ {\widehat{\theta}}^{\mathrm{HC1}} = (1, 1)\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC1}}(1, 1)' = 0$ identically! More generally, for $2 \le n _ {1} \le n - 2$ under arbitrary group heteroskedasticity ($\sigma _ {1}^{2}, \sigma _ {0}^{2}$), $1 - h _ {ii} = \frac{n _ {1}-1}{n _ {1}}$ on $D _ {i} = 1$ and $\frac{n _ {2}-1}{n _ {2}}$ on $D _ {i} = 0$ make $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}}$ **exactly conditionally unbiased** ($𝔼[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}} \mid 𝑿] = 𝑽 _ {\widehat{\beta}}$ even when $\sigma _ {1}^{2} \ne \sigma _ {0}^{2}$, because $𝑷$ is block-diagonal across the two groups!), whereas at $n _ {1} = 1$ ($h _ {11} = 1$) no unbiased estimator of $\sigma _ {1}^{2}$ (hence of $V _ {\widehat{\beta} _ {1}} = \sigma _ {1}^{2} + \frac{\sigma _ {0}^{2}}{n-1}$) exists over unrestricted heteroskedastic laws because a single observation $Y _ {1}$ cannot separate $\beta _ {1} + \beta _ {2}$ from $\sigma _ {1}^{2}$ (`hansen_2022_probabilitystatistics :: Definition (6.13 bias-corrected variance estimator)`).

**Note.** Section 4.16 Estimation with Sparse Dummy Variables. Source passage: Ch_04/Ch_04.md, lines 1063-1151; manuscript p. 118-119.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
