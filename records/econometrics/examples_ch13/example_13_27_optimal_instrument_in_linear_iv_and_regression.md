[Econometrics: records](../README.md) / [`examples_ch13`](README.md)

### Example (13.27 optimal instrument in linear IV and regression)

**Depends on:** Definition (13.27 optimal instrument in conditional moment models), Definition (13.8 efficient GMM estimator)

**Statement.**
In the linear model $e _ {i}(\beta)=Y _ {i}-X _ {i}^{\prime} \beta$ note that $R _ {i}=-𝔼\left[X _ {i} \mid Z _ {i}\right]$ and $\sigma _ {i}^{2}=𝔼\left[e _ {i}^{2} \mid Z _ {i}\right]$. This means the optimal instrument is $A _ {i}=\sigma _ {i}^{-2} 𝔼\left[X _ {i} \mid Z _ {i}\right]$. In the case of linear regression $X _ {i}=Z _ {i}$ so $A _ {i}=\sigma _ {i}^{-2} Z _ {i}$. Hence efficient GMM is equivalent to GLS!

In the case of endogenous variables note that the efficient instrument $A _ {i}$ involves the estimation of the conditional mean of $X$ given $Z$. In other words, to get the best instrument for $X$ we need the best conditional mean model for $X$ given $Z$ not just an arbitrary linear projection. The efficient instrument is also inversely proportional to the conditional variance of $e$. This is the same as the GLS estimator; namely that improved efficiency can be obtained if the observations are weighted inversely to the conditional variance of the errors.

**Note (addendum).** Mathematical completion: Well-posedness of $A _ {i} = \sigma _ {i}^{-2}𝔼[X _ {i} \mid Z _ {i}]$ requires $𝔼\Vert X _ {i}\Vert \lt \infty$, strict conditional variance positivity $\sigma _ {i}^{2} = 𝔼[e _ {i}^{2} \mid Z _ {i}] \gt 0$ a.s., and nonsingularity/finiteness of $𝑽 _ {\ast}^{-1} := 𝔼[\sigma _ {i}^{-2}𝔼[X _ {i} \mid Z _ {i}]𝔼[X _ {i} \mid Z _ {i}]^{\prime}] \gt 0$. When $X _ {i} = Z _ {i}$, measurability gives $𝔼[X _ {i} \mid X _ {i}] = X _ {i}$ a.s., so the sample moment equation $n^{-1}\sum _ {i=1}^{n}\sigma _ {i}^{-2}X _ {i}(Y _ {i} - X _ {i}^{\prime}\widehat{\beta}) = 0$ has exact closed-form solution $\widehat{\beta} _ {\mathrm{gls}} = (\sum _ {i=1}^{n}\sigma _ {i}^{-2}X _ {i}X _ {i}^{\prime})^{-1}(\sum _ {i=1}^{n}\sigma _ {i}^{-2}X _ {i}Y _ {i})$ with asymptotic variance $(𝔼[\sigma _ {i}^{-2}X _ {i}X _ {i}^{\prime}])^{-1}$. With endogenous $X _ {i}$, linear efficient GMM on $Z _ {i}$ attains Chamberlain's bound $𝑽 _ {\ast}$ if and only if $\sigma _ {i}^{-2}𝔼[X _ {i} \mid Z _ {i}] = 𝑪\Omega^{-1}Z _ {i}$ a.s. for a nonsingular $k \times k$ matrix $𝑪$ (for instance when $𝔼[X _ {i} \mid Z _ {i}] = \Gamma^{\prime}Z _ {i}$ is linear and $\sigma _ {i}^{2} \equiv \sigma^{2}$ is constant, where 2SLS is semiparametrically efficient; Newey and McFadden (1994, Section 5.4)).

**Note.** Section 13.27 Conditional Moment Equation Models. Source passage: Ch_13/Ch_13.md, lines 874-876; manuscript p. 435.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
