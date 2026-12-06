[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.5 normal regression likelihood and log-likelihood)

**Depends on:** Definition (5.5 normal regression model), Definition (5.5 likelihood)

**Statement.**
First, observe that model (5.1) is equivalent to the statement that the conditional density of $Y$ given $X$ takes the form

$$
    f(y \mid x)=\frac{1}{\left(2 \pi \sigma^{2}\right)^{1 / 2}} \exp \left(-\frac{1}{2 \sigma^{2}}\left(y-x^{\prime} \beta\right)^{2}\right) .
$$

Under the assumption that the observations are mutually independent this implies that the conditional density of $\left(Y _ {1}, \ldots, Y _ {n}\right)$ given $\left(X _ {1}, \ldots, X _ {n}\right)$ is

$$
    \begin{aligned}
    f\left(y _ {1}, \ldots, y _ {n} \mid x _ {1}, \ldots, x _ {n}\right) & =\prod _ {i=1}^{n} f\left(y _ {i} \mid x _ {i}\right) \cr
    & =\prod _ {i=1}^{n} \frac{1}{\left(2 \pi \sigma^{2}\right)^{1 / 2}} \exp \left(-\frac{1}{2 \sigma^{2}}\left(y _ {i}-x _ {i}^{\prime} \beta\right)^{2}\right) \cr
    & =\frac{1}{\left(2 \pi \sigma^{2}\right)^{n / 2}} \exp \left(-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(y _ {i}-x _ {i}^{\prime} \beta\right)^{2}\right) \cr
    & \stackrel{\text { def }}{=} L _ {n}\left(\beta, \sigma^{2}\right) .
    \end{aligned}
$$

This is called the **likelihood function** when evaluated at the sample data.

For convenience it is typical to work with the natural logarithm

$$
    \log L _ {n}\left(\beta, \sigma^{2}\right)=-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} \stackrel{\text { def }}{=} \ell _ {n}\left(\beta, \sigma^{2}\right) \qquad (5.2)
$$

which is called the **log-likelihood function**.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    e & \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right) .
    \end{aligned}
    \qquad (5.1)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (5.2) requires $n \ge 1$ and strict variance positivity $\sigma^{2} \in (0, \infty)$ so $2\pi\sigma^{2} \gt 0$, $L _ {n}(\beta, \sigma^{2}) \gt 0$, and $\ell _ {n} \in C^{\infty}(ℝ^{k} \times (0, \infty))$. Moreover, factoring the conditional density given the entire design matrix $𝑿 = (X _ {1}, \dots, X _ {n})'$ as $f(y _ {1}, \dots, y _ {n} \mid x _ {1}, \dots, x _ {n}) = \prod _ {i=1}^{n} f(y _ {i} \mid x _ {i})$ relies on mutual independence of the observation pairs $(Y _ {1}, X _ {1}), \dots, (Y _ {n}, X _ {n})$ (equivalently $𝒆 \perp 𝑿$ with $e _ {1}, \dots, e _ {n}$ mutually independent; in dynamic time-series regressions where $X _ {i}$ contains lagged dependent variables $Y _ {i-1}$, $\prod _ {i=1}^{n} f(y _ {i} \mid x _ {i})$ is instead the sequential prediction-error density conditional on initial values rather than the density conditional on the full matrix $𝑿$).

**Note.** Section 5.5 Normal Regression Model. Source passage: Ch_05/Ch_05.md, lines 189-214; manuscript p. 142-143.
