[Econometrics: records](../README.md) / [`ch27`](README.md)

### Definition (27.10 Heckman maximum likelihood estimator)

**Depends on:** Definition (27.10 Heckman sample selection model)

**Statement.**
The joint density of $S$ and $Y$ is

$$
    f(s, y \mid x, z)=ℙ[S=0 \mid x, z]^{1-s} f(y, S=1 \mid x, z)^{s} .
$$

The selection probability is $ℙ[S=0 \mid x, z]=1-\Phi\left(z^{\prime} \gamma\right)$. The conditional density component is

$$
    \begin{aligned}
    f(y, S=1, \mid x, z) & =\int _ {0}^{\infty} f\left(y, s^{\ast} \mid x, z\right) d s^{\ast} \cr
    & =\int _ {0}^{\infty} f\left(s^{\ast} \mid y, x, z\right) f(y \mid x, z) d s^{\ast} \cr
    & =\left(1-F\left(s^{\ast} \mid y, x, z\right)\right) f(y \mid x, z) .
    \end{aligned}
$$

The first equality holds because $S=1$ is the same as $S^{\ast}\gt0$. The second factors the joint density into the product of the conditional of $S^{\ast}$ given $Y$ and the marginal of $Y$. The marginal density of $Y$ is $\sigma^{-1} \phi\left(\left(y-x^{\prime} \beta\right) / \sigma\right)$. The conditional distribution of $S^{\ast}$ given $Y$ is $\mathrm{N}\left(Z^{\prime} \gamma+\frac{\sigma _ {21}}{\sigma^{2}}\left(Y-X^{\prime} \beta\right), 1-\frac{\sigma _ {21}}{\sigma^{2}}\right)$. Making these substitutions we obtain the joint mixed density

$$
    f(s, y \mid x, z)=\left(1-\Phi\left(z^{\prime} \gamma\right)\right)^{1-s}\left[\Phi\left(\frac{z^{\prime} \gamma+\frac{\sigma _ {21}}{\sigma^{2}}\left(y-x^{\prime} \beta\right)}{\sqrt{1-\frac{\sigma _ {21}}{\sigma^{2}}}}\right) \frac{1}{\sigma} \phi\left(\frac{y-x^{\prime} \beta}{\sigma}\right)\right]^{s} .
$$

Evaluated at the observations we obtain the log-likelihood function

$$
    \ell _ {n}\left(\beta, \gamma, \sigma^{2}, \sigma _ {21}\right)=\sum _ {S _ {i}=0} \log \left(1-\Phi\left(Z _ {i}^{\prime} \gamma\right)\right)+\sum _ {S _ {i}=1}\left[\log \Phi\left(\frac{Z _ {i}^{\prime} \gamma+\frac{\sigma _ {21}}{\sigma^{2}}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)}{\sqrt{1-\frac{\sigma _ {21}}{\sigma^{2}}}}\right)-\frac{1}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}\right] .
$$

The maximum likelihood estimator $\left(\widehat{\beta}, \widehat{\gamma}, \widehat{\sigma}^{2}, \widehat{\sigma} _ {21}\right)$ maximizes the log-likelihood.

**Note (printed slip).** In the conditional density display, the first line prints $\text{'}f(y, S=1, \mid x, z)$' with a stray comma before $\text{'}\mid$', and the third line prints $\text{'}(1 - F(s^{\ast} \mid y, x, z)) f(y \mid x, z)$' after integrating over $s^{\ast} \in (0, \infty)$; read $\text{'}f(y, S=1 \mid x, z)$' and $\text{'}(1 - F(0 \mid y, x, z)) f(y \mid x, z)$'.

**Note (printed slip).** In the conditional distribution of $S^{\ast}$ given $Y$, the joint mixed density, and the log-likelihood $\ell _ n(\beta, \gamma, \sigma^2, \sigma _ {21})$, the conditional variance is printed three times as $\text{'}1 - \frac{\sigma _ {21}}{\sigma^2}$' (and its square root as $\text{'}\sqrt{1 - \frac{\sigma _ {21}}{\sigma^2}}$'); read $\text{'}1 - \frac{\sigma _ {21}^2}{\sigma^2}$' (and $\text{'}\sqrt{1 - \frac{\sigma _ {21}^2}{\sigma^2}}$'), since $\mathop{\mathrm{var}}\nolimits(u \mid e) = 1 - \sigma _ {21}^2/\sigma^2$.

**Note (addendum).** Mathematical completion: Viewing $(S, Y)$ on the disjoint-union measurable space $\lbrace0\rbrace \sqcup (\lbrace1\rbrace \times ℝ)$ with $\sigma$-finite dominating measure $\mu := \delta _ {(0)} \oplus \lambda _ {\lbrace1\rbrace \times ℝ}$, the corrected density and log-likelihood (replacing the printed slip $1 - \sigma _ {21}/\sigma^{2}$ by $1 - \sigma _ {21}^{2}/\sigma^{2}$) are well-defined on the open parameter domain $(\beta, \gamma, \sigma^{2}, \sigma _ {21}) \in ℝ^{k} \times ℝ^{\ell} \times \lbrace(\sigma^{2}, \sigma _ {21}) \in (0, \infty) \times ℝ : \sigma _ {21}^{2} \lt \sigma^{2}\rbrace$ (equivalently ${\sigma \gt 0}$ and $\rho := \sigma _ {21}/\sigma \in (-1, 1)$, so $\Sigma _ {eu} \gt 0$ and $\sqrt{1 - \rho^{2}} \gt 0$). By `hansen_2022_probabilitystatistics :: Theorem 5.16`, conditional on $(X, Z) = (x, z)$ and $Y^{\ast} = y$ ($e = y - x'\beta$), $S^{\ast} \mid (Y^{\ast} = y, x, z) \sim \mathrm{N}\bigl(z'\gamma + \frac{\sigma _ {21}}{\sigma^{2}}(y - x'\beta),\thinspace 1 - \frac{\sigma _ {21}^{2}}{\sigma^{2}}\bigr)$, whence $1 - F _ {S^{\ast} \mid Y^{\ast}}(0 \mid y, x, z) = 1 - \Phi\bigl(\frac{-z'\gamma - (\sigma _ {21}/\sigma^{2})(y - x'\beta)}{\sqrt{1 - \sigma _ {21}^{2}/\sigma^{2}}}\bigr) = \Phi\bigl(\frac{z'\gamma + (\sigma _ {21}/\sigma^{2})(y - x'\beta)}{\sqrt{1 - \sigma _ {21}^{2}/\sigma^{2}}}\bigr)$ (`hansen_2022_probabilitystatistics :: Result (5.2 standard normal symmetry)`), and integrating over $y \in ℝ$ recovers $ℙ[S = 1 \mid x, z] = \Phi(z'\gamma)$, so $\int f(s, y \mid x, z)\thinspace d\mu = 1$. Unlike Type-1 Tobit (`Result (27.5 Olsen global concavity of reparameterized Tobit log-likelihood)`), the Heckman log-likelihood is not globally concave (even under unconstrained $(\log\sigma, \mathop{\mathrm{atanh}}\nolimits\rho) \in ℝ^{2}$ reparameterization) and may exhibit multiple local maxima (Olsen (1982); Nawata (1994)), motivating initialization at consistent two-step estimates (`Procedure (27.10 Heckman two-step estimator)`); under correct bivariate-normal specification and identification, the global MLE achieves the Cramér–Rao asymptotic variance bound.

**Note.** Section 27.10 Heckman's Model. Source passage: Ch_27/Ch_27.md, lines 435-463; manuscript p. 864-865.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Nawata, Kazumitsu (1994): “Estimation of sample selection bias models by the maximum likelihood estimator and Heckman's two-step estimator,” *Economics Letters*, 45, 33-40. · [DOI 10.1016/0165-1765(94)90053-1](https://doi.org/10.1016/0165-1765%2894%2990053-1) (3) Olsen, Randall J. (1982): “Distributional tests for selectivity bias and a more robust likelihood estimator,” *International Economic Review*, 23, 223-240. · [DOI 10.2307/2526473](https://doi.org/10.2307/2526473)
