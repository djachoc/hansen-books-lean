[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.21 leverage point)

**Depends on:** Definition (3.19 leverage value), Definition (3.21 influential observation), Definition (3.20 leave-one-out prediction and residual)

**Statement.**
One way to think about this is that a large leverage value $h _ {i i}$ gives the potential for observation $i$ to be influential. A large $h _ {i i}$ means that observation $i$ is unusual in the sense that the regressor $X _ {i}$ is far from its sample mean. We call an observation with large $h _ {i i}$ a **leverage point**. A leverage point is not necessarily influential as the latter also requires that the prediction error $\widetilde{e} _ {i}$ is large.

**Note (addendum).** Mathematical completion: When $𝑿 = [𝟏 _ {n}\mkern5mu 𝑿 _ {2}]$ includes an intercept and has $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, the decomposition $h _ {ii} = \frac{1}{n} + \frac{1}{n}(X _ {2i} - \bar{X} _ {2})^{\prime}\widehat{\boldsymbol{\Sigma}} _ {2}^{-1}(X _ {2i} - \bar{X} _ {2})$ with $\widehat{\boldsymbol{\Sigma}} _ {2} := n^{-1}\sum _ {j=1}^{n}(X _ {2j} - \bar{X} _ {2})(X _ {2j} - \bar{X} _ {2})^{\prime} \gt 0$ (`Theorem 3.6`) makes precise how $h _ {i i}$ measures squared sample Mahalanobis distance of $X _ {2i}$ from $\bar{X} _ {2}$ (whereas in a regression without an intercept, $h _ {ii} = X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i}$ measures ellipsoidal distance of $X _ {i}$ from the origin $𝟎 _ {k}$ rather than from $\bar{X}$).

**Note.** Section 3.21 Influential Observations. Source passage: Ch_03/Ch_03.md, lines 1200-1200; manuscript p. 85.
