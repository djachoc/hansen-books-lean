[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.4 normal linear regression log-likelihood and idealized target T0)

**Depends on:** Definition (28.4 Kullback-Leibler information criterion and target T)

**Statement.**
To gain further understanding we consider the simple case of the normal linear regression model with $K$ regressors. The log density of the model for the observations is

$$
    \log f(Y, 𝑿, \theta)=-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} . \qquad (28.11)
$$

The expected value at the true parameter values is $-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{n}{2}$. This means that the idealized value of $T$ is $T _ {0}=n \log \left(2 \pi \sigma^{2}\right)+n$. This would be the value obtained if there were no estimation error.

**Referenced equations:**

$$
    T=-2 𝔼\left[\int g(y) \log (\widehat{f}(y)) d y\right] . \qquad (28.9)
$$

**Note (addendum).** Mathematical completion: Assuming $\sigma^{2} \gt 0$, evaluating the Gaussian working log-likelihood (28.11) at the true slope vector $\beta$ and known $\sigma^{2}$ gives $𝔼[\log f(Y, 𝑿, \theta)] = -\frac{n}{2}\log(2\pi\sigma^{2}) - \frac{1}{2\sigma^{2}}\sum _ {i=1}^{n}𝔼[(Y _ {i} - X _ {i}^{\prime}\beta)^{2}] = -\frac{n}{2}\log(2\pi\sigma^{2}) - \frac{n}{2}$ (hence $T _ {0} = -2𝔼[\log f(Y, 𝑿, \theta)] = n\log(2\pi\sigma^{2}) + n$) whenever $𝔼[(Y _ {i} - X _ {i}^{\prime}\beta)^{2}] = \sigma^{2}$ for all $i = 1, \dots, n$—in particular, neither normality nor independence of the true errors $e _ {i} = Y _ {i} - X _ {i}^{\prime}\beta$ is required for $T _ {0}$.

**Note.** Defines the normal linear regression log-density (28.11) with $K$ regressors and the idealized no-estimation-error KLIC benchmark $T _ 0=n\log(2\pi\sigma^2)+n$. Section 28.4 Akaike Information Criterion for Regression. Source passage: Ch_28/Ch_28.md, lines 205-211; manuscript p. 874.
