# Probability and Statistics: Maximum Likelihood Estimation, examples

Records of *Probability and Statistics for Economists* by Bruce E. Hansen (Princeton University Press, 2022). They follow the manuscript that the author made public, dated 7 September 2021: theorem, equation, exercise and page numbers are the manuscript's and can differ from the printed book.

### Example (10.2 normal parametric family)

**Depends on:** Definition (10.2 parametric model and parameter space)

**Statement.**
For example, one parametric model is $X \sim \mathrm{~N}\left(\mu, \sigma^{2}\right)$, which has density $f\left(x \mid \mu, \sigma^{2}\right)=\sigma^{-1} \phi((x-\mu) / \sigma)$. The parameters are $\mu \in \mathbb{R}$ and $\sigma^{2}>0$.

**Note.** Section 3.12 defines the standard normal density φ. Section 10.2 Parametric Model. Source passage: Ch_10/Ch_10.md, lines 15-15; manuscript p. 192.

---

### Example (10.2 exponential parametric family)

**Depends on:** Definition (10.2 parametric model and parameter space)

**Statement.**
As another example, a parametric model is that $X$ is exponentially distributed with density $f(x \mid \lambda)=$ $\lambda^{-1} \exp (-x / \lambda)$ and parameter $\lambda>0$.

**Note (addendum).** Mathematical completion: The exponential density on $(\mathbb{R}, \mathscr{B}(\mathbb{R}))$ with Lebesgue dominating measure requires the explicit non-negative support indicator $x \ge 0$, i.e., $f(x \mid \lambda) = \lambda^{-1}\exp(-x/\lambda)\mathbb{1}\{x \ge 0\}$ for $x \in \mathbb{R}$ and $\lambda \in \Theta = (0, \infty)$, so that $\int_{-\infty}^{\infty} f(x \mid \lambda)\,dx = \int_{0}^{\infty} \lambda^{-1}\exp(-x/\lambda)\,dx = 1$ and the support $[0, \infty)$ does not depend on $\lambda$.

**Note.** Section 10.2 Parametric Model. Source passage: Ch_10/Ch_10.md, lines 17-17; manuscript p. 192.

---

### Example (10.2 exponential specification)

**Depends on:** Definition 10.2

**Statement.**
For example, suppose the true density is $f(x)=2 e^{-2 x}$. The exponential model $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$ is a correctly specific model with $\lambda_{0}=1 / 2$. The gamma model is also correctly specified with $\beta_{0}=1 / 2$ and $\alpha_{0}=1$. The lognormal model, in contrast, is mis-specified as there are no parameters such that the lognormal density equals $f(x)=2 e^{-2 x}$.

**Note (printed slip).** For f(x) = 2e⁻²ˣ, the text prints β₀ = 1/2; under the book's gamma rate parameterization f(x ∣ α, β) = β^α Γ(α)⁻¹ x^(α−1) exp(−xβ) (Section 3.17 and Exercise 10.11), read β₀ = 2.

**Note (addendum).** Mathematical completion: Both densities are supported on $(0, \infty)$ (with $f(x) = 2e^{-2x}\mathbb{1}\{x > 0\}$). To prove rigorously that the log-normal family is mis-specified ($P_{\mu,\sigma^{2}} \ne P_{0}$ for all $(\mu, \sigma^{2}) \in \mathbb{R} \times (0, \infty)$), observe that the log-normal density $g_{\mu,\sigma^{2}}(x) = (x\sigma\sqrt{2\pi})^{-1}\exp(-(\log x - \mu)^{2}/(2\sigma^{2}))$ on $(0, \infty)$ satisfies $\lim_{x \downarrow 0} g_{\mu,\sigma^{2}}(x) = 0$, whereas $\lim_{x \downarrow 0} 2e^{-2x} = 2$; by continuity on $(0, \infty)$, $\{x > 0 : g_{\mu,\sigma^{2}}(x) < 1 < 2e^{-2x}\}$ contains a non-empty open interval $(0, \delta)$ of positive Lebesgue measure, so $g_{\mu,\sigma^{2}} \ne f$ in $L^{1}$.

**Note.** Section 10.2 Parametric Model. Source passage: Ch_10/Ch_10.md, lines 33-33; manuscript p. 193.

---

### Example (10.2 normal mixture identification)

**Depends on:** Definition 10.2

**Statement.**
As another example suppose that the true density is $f(x)=\phi(x)$. In this case correctly specified models include the normal and the student t, but not, for example, the logistic. Consider the mixture of normals model $f\left(x \mid p, \mu_{1}, \sigma_{1}^{2}, \mu_{2}, \sigma_{2}^{2}\right)=p \phi_{\sigma_{1}}\left(x-\mu_{1}\right)+(1-p) \phi_{\sigma_{2}}\left(x-\mu_{2}\right)$. This includes $\phi(x)$ as a special case so it is a correct model, but the "true" parameter is not unique. True parameter values include $\left(p, \mu_{1}, \sigma_{1}^{2}, \mu_{2}, \sigma_{2}^{2}\right)=(p, 0,1,0,1)$ for any $p,\left(1,0,1, \mu_{2}, \sigma_{2}^{2}\right)$ for any $\mu_{2}$ and $\sigma_{2}^{2}$, and $\left(0, \mu_{1}, \sigma_{1}^{2}, 0,1\right)$ for any $\mu_{1}$ and $\sigma_{1}^{2}$. Thus while this model is correct it does not meet the above definition of correctly specified.

**Note (addendum).** Mathematical completion: For any finite degrees-of-freedom parameter $\nu \in (0, \infty)$, the Student $t_{\nu}$ density $f(x \mid \nu) = \frac{\Gamma((\nu+1)/2)}{\sqrt{\nu\pi}\,\Gamma(\nu/2)}(1 + x^{2}/\nu)^{-(\nu+1)/2}$ has polynomial tails and $\mathbb{E}_{\nu}[\vert X\vert^{\nu}] = +\infty$, whereas $\phi(x)$ has finite moments of all orders, so $f(\cdot \mid \nu) \ne \phi$ in $L^{1}$ for every finite $\nu \in (0, \infty)$; $\phi$ belongs to the Student $t$ family only if $\Theta$ is compactified to include the boundary limit $\nu = +\infty$ (equivalently reparameterized by $\theta = 1/\nu \in [0, \infty)$ with $\theta_{0} = 0 \in \partial\Theta$). For the logistic family $g(x \mid \mu, s) = s^{-1}e^{-(x-\mu)/s}/(1 + e^{-(x-\mu)/s})^{2}$ ($s > 0$), mis-specification follows from tail decay: $\lim_{\vert x\vert\to\infty} x^{-2}\log \phi(x) = -1/2$, whereas $\lim_{\vert x\vert\to\infty} x^{-2}\log g(x \mid \mu, s) = 0$ since $\log g(x \mid \mu, s) \sim -\vert x\vert/s$. Finally, in the two-component normal mixture, even when $(\mu_{1}, \sigma_{1}^{2}) \ne (\mu_{2}, \sigma_{2}^{2})$ and $p \in (0, 1)$, global point identification still fails on $(0,1) \times \mathbb{R} \times (0,\infty) \times \mathbb{R} \times (0,\infty)$ due to label switching $(p, \mu_{1}, \sigma_{1}^{2}, \mu_{2}, \sigma_{2}^{2}) \mapsto (1-p, \mu_{2}, \sigma_{2}^{2}, \mu_{1}, \sigma_{1}^{2})$ unless an ordering constraint such as $\mu_{1} < \mu_{2}$ (or $p > 1/2$) is imposed.

**Note.** Section 3.14 describes the normal as the limiting Student t distribution as the degrees of freedom tend to infinity. Section 3.25 gives the normal-mixture notation. Section 10.2 Parametric Model. Source passage: Ch_10/Ch_10.md, lines 35-35; manuscript p. 193.

---

### Example (10.3 exponential likelihood maximization)

**Depends on:** Definition 10.3, Definition 10.4

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. The likelihood function is

$$
    L_{n}(\lambda)=\prod_{i=1}^{n}\left(\frac{1}{\lambda} \exp \left(-\frac{X_{i}}{\lambda}\right)\right)=\frac{1}{\lambda^{n}} \exp \left(-\frac{n \bar{X}_{n}}{\lambda}\right) .
$$

The first order condition for maximization is

$$
    0=\frac{d}{d \lambda} L_{n}(\lambda)=-n \frac{1}{\lambda^{n+1}} \exp \left(-\frac{n \bar{X}_{n}}{\lambda}\right)+\frac{1}{\lambda^{n}} \exp \left(-\frac{n \bar{X}_{n}}{\lambda}\right) \frac{n \bar{X}_{n}}{\lambda^{2}} .
$$

Cancelling the common terms and solving we find the unique solution which is the MLE for $\lambda$ :

$$
    \widehat{\lambda}=\bar{X}_{n} .
$$

This likelihood function is displayed in Figure 10.1(a) for $\bar{X}_{n}=2$. The maximizer as marked is the MLE $\widehat{\lambda}$.

**Note (addendum).** Mathematical completion: Maximizing over $\lambda \in \Theta = (0, \infty)$ requires $X_{i} \ge 0$ for all $i$ and $\bar{X}_{n} > 0$, which hold with probability ${1}$ under continuous exponential sampling on $(0, \infty)$ for every $n \ge 1$ (whereas if $\bar{X}_{n} = 0$, $L_{n}(\lambda) = \lambda^{-n} \to +\infty$ as ${\lambda \downarrow 0}$ and no maximizer exists in $(0, \infty)$). Moreover, factoring $\frac{d}{d\lambda}L_{n}(\lambda) = \lambda^{-(n+2)}\exp(-n\bar{X}_{n}/\lambda)n(\bar{X}_{n} - \lambda)$ shows that $L_{n}'(\lambda) > 0$ on $(0, \bar{X}_{n})$ and $L_{n}'(\lambda) < 0$ on $(\bar{X}_{n}, \infty)$, which directly certifies $\widehat{\lambda} = \bar{X}_{n}$ as the unique global maximizer on $(0, \infty)$.

**Note.** The sample mean is defined in Section 6.5. Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 75-93; manuscript p. 194.

---

### Example (10.3 exponential log likelihood)

**Depends on:** Definition 10.5

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. The log-density is $\log f(x \mid \lambda)=-\log \lambda-x / \lambda$. The log-likelihood function is

$$
    \ell_{n}(\lambda) \equiv \log L_{n}(\lambda)=\sum_{i=1}^{n}\left(-\log \lambda-\frac{X_{i}}{\lambda}\right)=-n \log \lambda-\frac{n \bar{X}_{n}}{\lambda} .
$$

**Note (addendum).** Mathematical completion: Evaluating $\log f(X_{i} \mid \lambda) = -\log\lambda - X_{i}/\lambda$ requires $\lambda \in (0, \infty)$ and $X_{i} \ge 0$ for all $i = 1, \dots, n$ (under `Example (10.2 exponential parametric family)`, if $X_{i} < 0$ for any $i$ then $f(X_{i} \mid \lambda) = 0$ and $\ell_{n}(\lambda) = -\infty$).

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 105-109; manuscript p. 194.

---

### Example (10.3 Bernoulli log likelihood)

**Depends on:** Definition 10.5

**Statement.**
**Example**: $\pi(x \mid p)=p^{x}(1-p)^{1-x}$. The log mass function is $\log \pi(x)=x \log p+(1-x) \log (1-p)$. The log-likelihood function is

$$
    \ell_{n}(p)=\sum_{i=1}^{n} X_{i} \log p+\left(1-X_{i}\right) \log (1-p)=n \bar{X}_{n} \log p+n\left(1-\bar{X}_{n}\right) \log (1-p) .
$$

**Note (addendum).** Mathematical completion: Assumes binary observations $X_{i} \in \{0, 1\}$ ($i = 1, \dots, n$) and interior parameter $p \in (0, 1)$ so $\log p$ and $\log(1 - p)$ are finite (extending to $p \in [0, 1]$ under $0\log 0 := 0$ and $1\log 0 := -\infty$; in the intermediate sum, read $\sum_{i=1}^{n}(X_{i}\log p + (1 - X_{i})\log(1 - p))$ with both terms inside the summation); compare `hansen_2022_econometrics :: Definition (25.5 binary choice log-likelihood and MLE)`.

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 111-115; manuscript p. 194.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (10.3 exponential likelihood curvature)

**Depends on:** Example (10.3 exponential log likelihood), Theorem 10.1

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. The first order condition is

$$
    0=\frac{d}{d \lambda} \ell_{n}(\lambda)=-\frac{n}{\lambda}+\frac{n \bar{X}_{n}}{\lambda^{2}} .
$$

The unique solution is $\widehat{\lambda}=\bar{X}_{n}$. The second order condition is

$$
    \frac{d^{2}}{d \lambda^{2}} \ell_{n}(\widehat{\lambda})=\frac{n}{\widehat{\lambda}^{2}}-2 \frac{n \bar{X}_{n}}{\widehat{\lambda}^{3}}=-\frac{n}{\bar{X}_{n}^{2}}<0 .
$$

This verifies that $\widehat{\lambda}$ is a maximizer rather than a minimizer. This log-likelihood function is displayed in Figure 10.1(b) for $\bar{X}_{n}=2$. The maximizer as marked is the MLE $\widehat{\lambda}$, and equals the maximizer in panel (a). You can see that the likelihood $L_{n}(\lambda)$ in panel (a) and log-likelihood $\ell_{n}(\lambda)$ in panel (b) have similar shapes.

**Note (addendum).** Mathematical completion: Assuming $\bar{X}_{n} > 0$ (which holds almost surely), note that $\ell_{n}(\lambda) = -n\log\lambda - n\bar{X}_{n}/\lambda$ is *not* globally concave on $(0, \infty)$ because $\frac{d^{2}}{d\lambda^{2}}\ell_{n}(\lambda) = \frac{n}{\lambda^{3}}(\lambda - 2\bar{X}_{n}) > 0$ for all $\lambda > 2\bar{X}_{n}$. Checking $\ell_{n}''(\widehat{\lambda}) = -n/\bar{X}_{n}^{2} < 0$ alone certifies only a strict local maximum; global maximization on $(0, \infty)$ follows because $\frac{d}{d\lambda}\ell_{n}(\lambda) = \frac{n}{\lambda^{2}}(\bar{X}_{n} - \lambda)$ is strictly positive on $(0, \bar{X}_{n})$ and strictly negative on $(\bar{X}_{n}, \infty)$.

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 126-138; manuscript p. 195.

---

### Example (10.3 Bernoulli likelihood maximization)

**Depends on:** Example (10.3 Bernoulli log likelihood), Theorem 10.1

**Statement.**
**Example**: $\pi(x \mid p)=p^{x}(1-p)^{1-x}$. The first order condition is

$$
    0=\frac{d}{d p} \ell_{n}(p)=\frac{n \bar{X}_{n}}{p}-\frac{n\left(1-\bar{X}_{n}\right)}{1-p} .
$$

The unique solution is $\widehat{p}=\bar{X}_{n}$. The second order condition is

$$
    \frac{d^{2}}{d p^{2}} \ell_{n}(\widehat{p})=-\frac{n \bar{X}_{n}}{\widehat{p}^{2}}-\frac{n\left(1-\bar{X}_{n}\right)}{(1-\widehat{p})^{2}}=-\frac{n}{\widehat{p}(1-\widehat{p})}<0 .
$$

Thus $\widehat{p}$ is the maximizer.

**Note (addendum).** Mathematical completion: The displayed first- and second-order conditions require an interior sample mean $\bar{X}_{n} \in (0, 1)$, on which $\frac{d^{2}}{dp^{2}}\ell_{n}(p) = -\frac{n\bar{X}_{n}}{p^{2}} - \frac{n(1-\bar{X}_{n})}{(1-p)^{2}} < 0$ for all $p \in (0, 1)$ gives strict global concavity and $\lim_{p \downarrow 0}\ell_{n}(p) = \lim_{p \uparrow 1}\ell_{n}(p) = -\infty$. However, for any $p_{0} \in (0, 1)$ and finite $n \ge 1$, the boundary realizations $\bar{X}_{n} = 0$ and $\bar{X}_{n} = 1$ occur with strictly positive probability $(1 - p_{0})^{n} + p_{0}^{n} > 0$: on $\{\bar{X}_{n} \in \{0, 1\}\}$ the displayed second derivative $-\frac{n}{\widehat{p}(1-\widehat{p})}$ divides by zero, $L_{n}(p)$ has no maximizer on the open interval $\Theta = (0, 1)$ (an instance of complete separation, cf. `hansen_2022_econometrics :: Result (25.5 global concavity of probit and logit log-likelihoods)`), and $\widehat{p} = \bar{X}_{n} \in \{0, 1\}$ is the unique boundary maximizer of $L_{n}(p) = p^{n\bar{X}_{n}}(1-p)^{n(1-\bar{X}_{n})}$ only when the parameter space is closed to $\Theta = [0, 1]$ (with $0^{0} := 1$).

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 140-152; manuscript p. 195-196.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (10.4 exponential population maximum)

**Depends on:** Definition (10.4 expected log density)

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. The log density is $\log f(x \mid \lambda)=-\log \lambda-x / \lambda$ which has expected value

$$
    \ell(\lambda)=\mathbb{E}[\log f(X \mid \lambda)]=\mathbb{E}[-\log \lambda-X / \lambda]=-\log \lambda-\frac{\mathbb{E}[X]}{\lambda}=-\log \lambda-\frac{\lambda_{0}}{\lambda} .
$$

The first order condition for maximization is $-\lambda^{-1}+\lambda_{0} \lambda^{-2}=0$ which has the unique solution $\lambda=\lambda_{0}$. The second order condition is negative so this is a maximum. This shows that the true parameter $\lambda_{0}$ is the maximizer of $\mathbb{E}[\log f(X \mid \lambda)]$.

**Note (addendum).** Mathematical completion: Assumes $\lambda \in \Theta = (0, \infty)$ and $\lambda_{0} > 0$. Because $\ell''(\lambda) = \lambda^{-3}(\lambda - 2\lambda_{0})$ becomes strictly positive for $\lambda > 2\lambda_{0}$, $\ell$ is not globally concave on $(0, \infty)$; global maximization at $\lambda_{0}$ follows from $\ell'(\lambda) = \lambda^{-2}(\lambda_{0} - \lambda)$ being strictly positive on $(0, \lambda_{0})$ and strictly negative on $(\lambda_{0}, \infty)$, which in fact holds under *any* true distribution on $[0, \infty)$ with finite positive mean $\lambda_{0} = \mathbb{E}[X] > 0$ (Gourieroux, Monfort, and Trognon (1984, Property 4)).

**Note.** Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 184-190; manuscript p. 196.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471)

---

### Example (10.4 Bernoulli population maximum)

**Depends on:** Definition (10.4 expected log density)

**Statement.**
**Example**: $\pi(x \mid p)=p^{x}(1-p)^{1-x}$. The log density is $\log \pi(x \mid p)=x \log p+(1-x) \log (1-p)$ which has expected value

$$
    \ell(p)=\mathbb{E}[\log \pi(X \mid p)]=\mathbb{E}[X \log p+(1-X) \log (1-p)]=p_{0} \log p+\left(1-p_{0}\right) \log (1-p) .
$$

The first order condition for maximization is

$$
    \frac{p_{0}}{p}-\frac{1-p_{0}}{1-p}=0
$$

which has the unique solution $p=p_{0}$. The second order condition is negative. Hence the true parameter $p_{0}$ is the maximizer of $\mathbb{E}[\log \pi(X \mid p)]$.

**Note (addendum).** Mathematical completion: Solving the interior first-order condition requires $p_{0} \in (0, 1)$, in which case $\ell''(p) = -p_{0}/p^{2} - (1-p_{0})/(1-p)^{2} < 0$ for all $p \in (0, 1)$ gives strict global concavity on $(0, 1)$ while $\ell(0) = \ell(1) = -\infty < \ell(p_{0})$ rules out the endpoints of $[0, 1]$. In the degenerate boundary cases $p_{0} = 0$ or $p_{0} = 1$ on $\Theta = [0, 1]$ (with $0\log 0 := 0$), $\ell(p) = \log(1-p)$ or $\ell(p) = \log p$ is still uniquely maximized at $p = p_{0}$, but by strict monotonicity at the boundary rather than a zero-derivative condition.

**Note.** Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 192-204; manuscript p. 196.

---

### Example (10.4 normal population maximum)

**Depends on:** Definition (10.4 expected log density)

**Statement.**
**Example**: Normal distribution with known variance. The density of $X$ is

$$
    f(x \mid \mu)=\frac{1}{\left(2 \pi \sigma_{0}^{2}\right)^{1 / 2}} \exp \left(-\frac{(x-\mu)^{2}}{2 \sigma_{0}^{2}}\right) .
$$

The log density is

$$
    \log f(x \mid \mu)=-\frac{1}{2} \log \left(2 \pi \sigma_{0}^{2}\right)-\frac{(x-\mu)^{2}}{2 \sigma_{0}^{2}} .
$$

Thus

$$
    \ell(\mu)=-\frac{1}{2} \log \left(2 \pi \sigma_{0}^{2}\right)-\frac{\mathbb{E}\left[(X-\mu)^{2}\right]}{2 \sigma_{0}^{2}}=-\frac{1}{2} \log \left(2 \pi \sigma_{0}^{2}\right)-\frac{\left(\mu_{0}-\mu\right)^{2}}{2 \sigma_{0}^{2}}-\frac{1}{2 \sigma_{0}^{2}} .
$$

As this is a quadratic in $\mu$ we can see by inspection that it is maximized at $\mu=\mu_{0}$.

**Note (printed slip).** In the display for ℓ(μ), the final term is printed as −1/(2σ₀²); since E[(X − μ)²] = (μ₀ − μ)² + σ₀², read −1/2.

**Note (addendum).** Mathematical completion: Assumes $\sigma_{0}^{2} > 0$ and uses the orthogonal second-moment decomposition $\mathbb{E}[(X - \mu)^{2}] = \mathbb{E}[((X - \mu_{0}) + (\mu_{0} - \mu))^{2}] = \operatorname{var}[X] + (\mu_{0} - \mu)^{2} = \sigma_{0}^{2} + (\mu_{0} - \mu)^{2}$ (`Theorem 2.5`). Since $-(\mu - \mu_{0})^{2}/(2\sigma_{0}^{2}) \le 0$ with equality if and only if $\mu = \mu_{0}$, $\mu_{0} = \mathbb{E}[X]$ uniquely maximizes $\ell(\mu)$ over $\mathbb{R}$ for *every* distribution with finite variance $\sigma_{0}^{2} < \infty$, whether normal or not (Gourieroux, Monfort, and Trognon (1984, Theorem 1)).

**Note.** Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 206-224; manuscript p. 197.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471)

---

### Example (10.5 exponential rate transformation)

**Depends on:** Example (10.3 exponential likelihood maximization), Theorem 10.3

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. We know the MLE is $\widehat{\lambda}=\bar{X}_{n}$. Set $\beta=1 / \lambda$ so $h(\lambda)=1 / \lambda$. The log density of the reparameterized model is $\log f(x \mid \beta)=\log \beta-x \beta$. The log-likelihood function is

$$
    \ell_{n}(\beta)=n \log \beta-\beta n \bar{X}_{n}
$$

which has maximizer $\widehat{\beta}=1 / \bar{X}_{n}=h\left(\bar{X}_{n}\right)$ as claimed.

**Note (addendum).** Mathematical completion: Assumes $\bar{X}_{n} > 0$ (which holds with probability ${1}$), with $h : (0, \infty) \to (0, \infty)$, $h(\lambda) = 1/\lambda$, a smooth bijection. Unlike the scale log-likelihood $\ell_{n}(\lambda)$ (`Example (10.3 exponential likelihood curvature)`), the canonical exponential-family rate log-likelihood $\ell_{n}^{*}(\beta) = n\log\beta - n\bar{X}_{n}\beta$ is strictly globally concave on $(0, \infty)$ since $\frac{d^{2}}{d\beta^{2}}\ell_{n}^{*}(\beta) = -n/\beta^{2} < 0$ for all $\beta > 0$, so the unique critical point $\widehat{\beta} = 1/\bar{X}_{n}$ is immediately certified as the unique global maximizer (just as Olsen's reparameterization $(\alpha, h) = (\beta/\sigma, 1/\sigma)$ globally concavifies the Tobit log-likelihood in `hansen_2022_econometrics :: Result (27.5 Olsen global concavity of reparameterized Tobit log-likelihood)`).

**Note.** Section 10.5 Invariance Property. Source passage: Ch_10/Ch_10.md, lines 234-240; manuscript p. 197.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (10.6 normal mean)

**Depends on:** Procedure (10.6 maximum likelihood estimation)

**Statement.**
**Example**: Normal distribution with known variance. The density of $X$ is

$$
    f(x \mid \mu)=\frac{1}{\left(2 \pi \sigma_{0}^{2}\right)^{1 / 2}} \exp \left(-\frac{(x-\mu)^{2}}{2 \sigma_{0}^{2}}\right) .
$$

The log density is

$$
    \log f(x \mid \mu)=-\frac{1}{2} \log \left(2 \pi \sigma_{0}^{2}\right)-\frac{(x-\mu)^{2}}{2 \sigma_{0}^{2}} .
$$

The log likelihood is

$$
    \ell_{n}(\mu)=-\frac{n}{2} \log \left(2 \pi \sigma_{0}^{2}\right)-\frac{1}{2 \sigma_{0}^{2}} \sum_{i=1}^{n}\left(X_{i}-\mu\right)^{2} .
$$

The F.O.C. for $\widehat{\mu}$ is

$$
    \frac{\partial}{\partial \mu} \ell_{n}(\widehat{\mu})=\frac{1}{\sigma_{0}^{2}} \sum_{i=1}^{n}\left(X_{i}-\widehat{\mu}\right)=0 .
$$

The solution is

$$
    \widehat{\mu}=\bar{X}_{n} .
$$

The S.O.C. is

$$
    \frac{\partial^{2}}{\partial \mu^{2}} \ell_{n}(\widehat{\mu})=-\frac{n}{\sigma_{0}^{2}}<0
$$

as required. The log-likelihood is displayed in Figure 10.2 for $\bar{X}_{n}=1$. The maximizer is marked as the MLE.

**Note (addendum).** Mathematical completion: Assumes $n \ge 1$ and known $\sigma_{0}^{2} > 0$. Because $\frac{d^{2}}{d\mu^{2}}\ell_{n}(\mu) = -n/\sigma_{0}^{2} < 0$ is constant and strictly negative on $\Theta = \mathbb{R}$ (equivalently, completing the square gives $\sum_{i=1}^{n}(X_{i} - \mu)^{2} = \sum_{i=1}^{n}(X_{i} - \bar{X}_{n})^{2} + n(\bar{X}_{n} - \mu)^{2}$), $\ell_{n}$ is strictly globally concave and coercive ($\lim_{\vert\mu\vert\to\infty}\ell_{n}(\mu) = -\infty$), so $\widehat{\mu} = \bar{X}_{n}$ is the unique global maximizer for every sample realization; compare `hansen_2022_econometrics :: Result (5.5 normal regression maximum likelihood estimates)`.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 255-291; manuscript p. 198.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (10.6 normal variance)

**Depends on:** Procedure (10.6 maximum likelihood estimation)

**Statement.**
**Example:** Normal distribution with known mean. The density of $X$ is

$$
    f\left(x \mid \sigma^{2}\right)=\frac{1}{\left(2 \pi \sigma^{2}\right)^{1 / 2}} \exp \left(-\frac{\left(x-\mu_{0}\right)^{2}}{2 \sigma^{2}}\right) .
$$

The log density is

$$
    \log f\left(x \mid \sigma^{2}\right)=-\frac{1}{2} \log (2 \pi)-\frac{1}{2} \log \left(\sigma^{2}\right)-\frac{\left(x-\mu_{0}\right)^{2}}{2 \sigma^{2}} .
$$

The log likelihood is

$$
    \ell_{n}\left(\sigma^{2}\right)=-\frac{n}{2} \log (2 \pi)-\frac{n}{2} \log \left(\sigma^{2}\right)-\frac{\sum_{i=1}^{n}\left(X_{i}-\mu_{0}\right)^{2}}{2 \sigma^{2}} .
$$

The F.O.C. for $\widehat{\sigma}^{2}$ is

$$
    0=-\frac{n}{2 \widehat{\sigma}^{2}}+\frac{\sum_{i=1}^{n}\left(X_{i}-\mu_{0}\right)^{2}}{2 \widehat{\sigma}^{4}} .
$$

The solution is

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum_{i=1}^{n}\left(X_{i}-\mu_{0}\right)^{2} .
$$

The S.O.C. is

$$
    \frac{\partial^{2}}{\partial\left(\sigma^{2}\right)^{2}} \ell_{n}\left(\widehat{\sigma}^{2}\right)=\frac{n}{2 \widehat{\sigma}^{4}}-\frac{\sum_{i=1}^{n}\left(X_{i}-\mu_{0}\right)^{2}}{\widehat{\sigma}^{6}}=-\frac{n}{2 \widehat{\sigma}^{4}}<0
$$

as required. The log-likelihood is displayed in Figure 10.3 for $\widehat{\sigma}^{2}=1$. The maximizer is marked as the MLE.

**Note (addendum).** Mathematical completion: Existence of a maximizer on $\Theta = (0, \infty)$ requires $\sum_{i=1}^{n}(X_{i} - \mu_{0})^{2} > 0$, which holds with probability ${1}$ under any continuous distribution for all $n \ge 1$ (if $X_{1} = \dots = X_{n} = \mu_{0}$, $\ell_{n}(\sigma^{2}) = -\frac{n}{2}\log(2\pi\sigma^{2}) \to +\infty$ as $\sigma^{2} \downarrow 0$). Because $\frac{\partial^{2}}{\partial(\sigma^{2})^{2}}\ell_{n}(\sigma^{2}) = \frac{n}{2\sigma^{6}}(\sigma^{2} - 2\widehat{\sigma}^{2}) > 0$ for $\sigma^{2} > 2\widehat{\sigma}^{2}$, $\ell_{n}(\sigma^{2})$ is not globally concave in $\sigma^{2}$ on $(0, \infty)$ (though reparameterizing by the precision $\tau = 1/\sigma^{2} > 0$ makes $\ell_{n}^{*}(\tau) = \frac{n}{2}\log(\frac{\tau}{2\pi}) - \frac{n\widehat{\sigma}^{2}}{2}\tau$ strictly globally concave via `Theorem 10.3`); directly in $\sigma^{2}$, global maximization at $\widehat{\sigma}^{2}$ follows from $\frac{\partial}{\partial(\sigma^{2})}\ell_{n}(\sigma^{2}) = \frac{n}{2\sigma^{4}}(\widehat{\sigma}^{2} - \sigma^{2})$ being $> 0$ on $(0, \widehat{\sigma}^{2})$ and $< 0$ on $(\widehat{\sigma}^{2}, \infty)$.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 293-329; manuscript p. 198.

---

### Example (10.6 uniform upper endpoint)

**Depends on:** Definition 10.4

**Statement.**
**Example**: $X \sim U[0, \theta]$. This is a tricky case. The density of $X$ is

$$
    f(x \mid \theta)=\frac{1}{\theta}, \quad 0 \leq x \leq \theta .
$$

The log density is

$$
    \log f(x \mid \theta)=\left\{\begin{array}{cc}
    -\log (\theta) & 0 \leq x \leq \theta \cr
    -\infty & \text { otherwise } .
    \end{array}\right.
$$

Let $M_{n}=\max _{i \leq n} X_{i}$. The log likelihood is

$$
    \ell_{n}(\theta)=\left\{\begin{array}{cc}
    -n \log (\theta) & M_{n} \leq \theta \cr
    -\infty & \text { otherwise } .
    \end{array}\right.
$$

This is an unusually shaped log likelihood. It is negative infinity for $\theta<M_{n}$ and finite for $\theta \geq M_{n}$. It takes its maximum at $\theta=M_{n}$ and is negatively sloped for $\theta>M_{n}$. Thus the log-likelihood is maximized at $M_{n}$. This means

$$
    \widehat{\theta}=\max _{i \leq n} X_{i} .
$$

Perhaps this is not surprising. By setting $\widehat{\theta}=\max _{i \leq n} X_{i}$ the density $U[0, \widehat{\theta}]$ is consistent with the observed data. Among all densities consistent with the observed data this density has the highest density. This achieves the highest likelihood and so is the MLE.

An interesting and different feature of this likelihood is that the likelihood is not differentiable at the maximum. Thus the MLE does not satisfy a first order condition. Hence the MLE cannot be found by solving first order conditions.

The log-likelihood is displayed in Figure 10.4 for $M_{n}=0.9$. The maximum is marked as the MLE. The sample points are indicated by the X marks.

**Note (addendum).** Mathematical completion: With parameter space $\Theta = (0, \infty)$, existence of $\widehat{\theta} = M_{n} \in (0, \infty)$ requires $X_{i} \ge 0$ for all $i \le n$ and $M_{n} > 0$, both holding with probability ${1}$ under $\mathrm{Uniform}[0, \theta_{0}]$ ($\theta_{0} > 0$), and strict decrease of $\theta \mapsto -n\log\theta$ on $[M_{n}, \infty)$ (with $\ell_{n}(\theta) = -\infty$ on $(0, M_{n})$) certifies $M_{n}$ as the unique global maximizer. Because the support $[0, \theta]$ moves with $\theta$ (van der Vaart (1998, Example 5.37), van der Vaart (1998, Counterexample 7.9)), this non-regular MLE converges at rate $n$ rather than $\sqrt{n}$ to a non-normal limit: since $\mathbb{P}_{\theta_{0}}(M_{n} \le t) = (t/\theta_{0})^{n}$ on $[0, \theta_{0}]$, $\mathbb{E}_{\theta_{0}}[M_{n}] = \frac{n}{n+1}\theta_{0}$, $\operatorname{mse}[M_{n}] = \frac{2\theta_{0}^{2}}{(n+1)(n+2)} = O(n^{-2})$, the bias-corrected unbiased estimator $\widetilde{\theta} = \frac{n+1}{n}M_{n}$ has $\operatorname{var}_{\theta_{0}}[\widetilde{\theta}] = \frac{\theta_{0}^{2}}{n(n+2)} = O(n^{-2})$ (strictly beating the formal $O(n^{-1})$ inverse-score-moment quantity $\theta_{0}^{2}/n$), and $\mathbb{P}_{\theta_{0}}(n(\theta_{0} - M_{n}) > u) = (1 - \frac{u}{n\theta_{0}})^{n} \to e^{-u/\theta_{0}}$ ($u \ge 0$) gives $n(\theta_{0} - \widehat{\theta}) \xrightarrow{d} \mathrm{Exponential}(\theta_{0})$.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 334-364, 369-371; manuscript p. 199-200.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (10.6 mixture probability)

**Depends on:** Procedure (10.6 maximum likelihood estimation)

**Statement.**
**Example**: Mixture. Suppose that $X \sim f_{1}(x)$ with probability $p$ and $X \sim f_{2}(X)$ with probability ${1}-p$ where the densities $f_{1}$ and $f_{2}$ are known. The density of $X$ is

$$
    f(x \mid p)=f_{1}(x) p+f_{2}(x)(1-p) .
$$

The log-likelihood function is

$$
    \ell_{n}(p)=\sum_{i=1}^{n} \log \left(f_{1}\left(X_{i}\right) p+f_{2}\left(X_{i}\right)(1-p)\right) .
$$

The F.O.C. for $\widehat{p}$ is

$$
    0=\sum_{i=1}^{n} \frac{f_{1}\left(X_{i}\right)-f_{2}\left(X_{i}\right)}{f_{1}\left(X_{i}\right) \widehat{p}+f_{2}\left(X_{i}\right)(1-\widehat{p})} .
$$

This does not have an algebraic solution. Instead, $\widehat{p}$ must be found numerically.

The log-likelihood is displayed in Figure 10.5 for $f_{1}(x)=\phi(x-1)$ and $f_{2}(x)=\phi(x+1)$ and given three data points $\{-1, 0.5, 1.5\}$. The maximizer $\widehat{p}=0.69$ is marked as the MLE.

**Note (printed slip).** In the opening sentence, 'X ~ f₂(X)' prints uppercase X as the density argument; read f₂(x).

**Note (addendum).** Mathematical completion: Assume $f_{1}(X_{i}) + f_{2}(X_{i}) > 0$ for all $i = 1, \dots, n$ and parameter space $\Theta = [0, 1]$ (with $f_{1}(X_{i}) \ne f_{2}(X_{i})$ for at least one $i$ so $\ell_{n}$ is non-constant). Since $\ell_{n}''(p) = -\sum_{i=1}^{n}\frac{(f_{1}(X_{i}) - f_{2}(X_{i}))^{2}}{(f_{1}(X_{i})p + f_{2}(X_{i})(1-p))^{2}} < 0$ on $(0, 1)$, $\ell_{n}$ is strictly globally concave on $[0, 1]$. However, because $[0, 1]$ has boundaries at ${0}$ and ${1}$, an interior root $\widehat{p} \in (0, 1)$ of $\ell_{n}'(\widehat{p}) = 0$ exists if and only if the one-sided boundary derivatives satisfy $\ell_{n}'(0+) = \sum_{i=1}^{n}\frac{f_{1}(X_{i}) - f_{2}(X_{i})}{f_{2}(X_{i})} > 0$ and $\ell_{n}'(1-) = \sum_{i=1}^{n}\frac{f_{1}(X_{i}) - f_{2}(X_{i})}{f_{1}(X_{i})} < 0$ (for the plotted data $\{-1, 0.5, 1.5\}$ with $f_{1}(x) = \phi(x-1)$ and $f_{2}(x) = \phi(x+1)$, $\ell_{n}'(0+) \approx 19.94 > 0 > \ell_{n}'(1-) \approx -4.81$, yielding unique interior maximizer $\widehat{p} \approx 0.6885$); if $\ell_{n}'(0+) \le 0$ then $\widehat{p} = 0$, and if $\ell_{n}'(1-) \ge 0$ then $\widehat{p} = 1$.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 373-393; manuscript p. 200.

---

### Example (10.6 double exponential location)

**Depends on:** Definition 10.5, Definition 10.4

**Statement.**
**Example**: Double Exponential. The density is $f(x \mid \theta) \sim 2^{-1} \exp (-\vert x-\theta\vert)$. The log density is $\log f(x \mid \theta)=$ $-\log (2)-\vert x-\theta\vert$. The log-likelihood is

$$
    \ell_{n}(\theta)=-n \log (2)-\sum_{i=1}^{n}\left\vert X_{i}-\theta\right\vert .
$$

This function is continuous and piecewise linear in $\theta$, with kinks at the $n$ sample points (when the $X_{i}$ have no ties). The derivative of $\ell_{n}(\theta)$ for $\theta$ not at a kink point is

$$
    \frac{d}{d \theta} \ell_{n}(\theta)=\sum_{i=1}^{n} \operatorname{sgn}\left(X_{i}-\theta\right)
$$

where $\operatorname{sgn}(x)=\mathbb{1}\{x>0\}-\mathbb{1}\{x<0\}$ is "the sign of $x$ ". $\frac{d}{d \theta} \ell_{n}(\theta)$ is a decreasing step function with steps of size -2 at each of the the $n$ sample points. $\frac{d}{d \theta} \ell_{n}(\theta)$ equals $n$ for $\theta>\max _{i} X_{i}$ and equals $-n$ for $\theta<\min X_{i}$. The F.O.C. for $\widehat{\theta}$ is

$$
    \frac{d}{d \theta} \ell_{n}(\widehat{\theta})=\sum_{i=1}^{n} \operatorname{sgn}\left(X_{i}-\widehat{\theta}\right)=0
$$

To find the solution we separately consider the cases of odd and even $n$. If $n$ is odd, $\frac{d}{d \theta} \ell_{n}(\theta)$ crosses 0 at the $(n+1) / 2$ ordered observation (the $(n+1) / 2$ order statistic) which correspond to the sample mean. Thus the MLE is the sample median. If $n$ is even, $\frac{d}{d \theta} \ell_{n}(\theta)$ equals 0 on the interval between the $n / 2$ and $n / 2+1$ ordered observations. The F.O.C. holds for all $\theta$ on this interval. Thus any value in this interval is a valid MLE. It is typical to define the MLE as the mid-point, which also corresponds to the sample median. So for both odd and even $n$ the MLE $\widehat{\theta}$ equals the sample median.

Two examples of the log-likelihood are displayed in Figure 10.6. Panel (a) shows the log-likelihood for a sample with observations $\{1,2,3,3.5,3.75\}$ and panel (a) shows the case of observations $\{1,2,3,3.5,3.75,4\}$. Panel (a) has an odd number of observations so has a unique MLE $\widehat{\theta}=3$ as marked. Panel (b) has an even number of observations so the maximum is achieved by an interval. The midpoint $\widehat{\theta}=3.25$ is marked. In both cases the log-likelihood is continuous piece-wise linear and concave with kinks at the observations.

**Note (printed slip).** The text prints that (d/dθ)ℓₙ(θ) equals n for θ > max_i X_i and −n for θ < min X_i; from the displayed sum of sgn(X_i − θ), read −n for θ > max_i X_i and n for θ < min X_i.

**Note (printed slip).** The middle order statistic is called the sample mean, then correctly identified as the sample median in the next sentence.

**Note (printed slip).** The second sample is assigned to panel (a), but the six-observation sample is in panel (b).

**Note (addendum).** Mathematical completion: Read $f(x \mid \theta) = 2^{-1}\exp(-\vert x - \theta\vert)$ in the opening sentence. When $n$ is odd, $\ell_{n}(\theta) = -n\log 2 - \sum_{i=1}^{n}\vert X_{i} - \theta\vert$ is not differentiable at the kink $\widehat{\theta} = X_{((n+1)/2)}$, so the classical derivative $\frac{d}{d\theta}\ell_{n}(\widehat{\theta})$ does not exist there (van der Vaart (1998, Example 5.4)). A rigorous derivation valid for *any* sample $X_{(1)} \le \dots \le X_{(n)}$ (with or without ties) uses the one-sided directional derivatives (concave superdifferential) of $\ell_{n}$: for all $\theta \in \mathbb{R}$, $D_{-}\ell_{n}(\theta) := \lim_{h \downarrow 0} h^{-1}(\ell_{n}(\theta) - \ell_{n}(\theta - h)) = \sum_{i=1}^{n}(\mathbb{1}\{X_{i} \ge \theta\} - \mathbb{1}\{X_{i} < \theta\}) = n - 2\#\{i : X_{i} < \theta\}$ and $D_{+}\ell_{n}(\theta) := \lim_{h \downarrow 0} h^{-1}(\ell_{n}(\theta + h) - \ell_{n}(\theta)) = \sum_{i=1}^{n}(\mathbb{1}\{X_{i} > \theta\} - \mathbb{1}\{X_{i} \le \theta\}) = 2\#\{i : X_{i} > \theta\} - n$. By concavity, $\widehat{\theta} \in \mathbb{R}$ globally maximizes $\ell_{n}$ iff $D_{+}\ell_{n}(\widehat{\theta}) \le 0 \le D_{-}\ell_{n}(\widehat{\theta})$, i.e., $\#\{i : X_{i} < \widehat{\theta}\} \le n/2$ and $\#\{i : X_{i} > \widehat{\theta}\} \le n/2$, yielding the exact argmax set $\{X_{((n+1)/2)}\}$ for odd $n$ and $[X_{(n/2)}, X_{(n/2+1)}]$ for even $n$; see also van der Vaart (1998, Example 5.11) and `hansen_2022_econometrics :: Theorem 22.6`.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 398-416, 421-421; manuscript p. 201-202.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (10.7 non-regular likelihood models)

**Depends on:** Definition (10.7 regularity and non-regular models)

**Statement.**
For example, a model which fails the support assumption is the uniform distribution $U[0, \theta]$, as the support $[0, \theta]$ depends on $\theta$. A model which fails the boundary condition is the mixture of normals $f\left(x \mid p, \mu_{1}, \sigma_{1}^{2}, \mu_{2}, \sigma_{2}^{2}\right)=p \phi_{\sigma_{1}}\left(x-\mu_{1}\right)+(1-p) \phi_{\sigma_{2}}\left(x-\mu_{2}\right)$ when $p=0$ or $p=1$.

**Note (addendum).** Mathematical completion: In the uniform model $U[0, \theta]$ ($\theta_{0} > 0$), the moving upper support endpoint violates DQM (van der Vaart (1998, Counterexample 7.9)) and invalidates differentiation under $\int_{0}^{\theta}$, giving $\mathbb{E}_{\theta_{0}}[S] = -1/\theta_{0} \ne 0$ and a non-normal $O_{p}(n^{-1})$ MLE (`Example (10.6 uniform upper endpoint)`, van der Vaart (1998, Example 5.37)). In the normal mixture $p\phi_{\sigma_{1}}(x - \mu_{1}) + (1-p)\phi_{\sigma_{2}}(x - \mu_{2})$ at $p_{0} = 0$ or $p_{0} = 1$, non-regularity combines two distinct failures: (i) $p_{0} \in \partial[0, 1]$ lies on the boundary of the parameter space—even when $(\mu_{1}, \sigma_{1}^{2}) \ne (\mu_{2}, \sigma_{2}^{2})$ are known, projecting the Gaussian score onto the tangent cone $\mathbb{R}_{+}$ at $p_{0} = 0$ yields the censored half-normal limit $\sqrt{n}(\widehat{p} - 0) \xrightarrow{d} \max(Z, 0)$ with $Z \sim \mathrm{N}(0, \mathscr{I}_{p}^{-1})$ (Chernoff (1954, Theorem 2), van der Vaart (1998, Theorem 7.12), Andrews (1999, Theorem 3))—and (ii) when $(\mu_{1}, \sigma_{1}^{2}, \mu_{2}, \sigma_{2}^{2})$ are unknown, the absent component's nuisance parameters $(\mu_{1}, \sigma_{1}^{2})$ (if $p_{0} = 0$) or $(\mu_{2}, \sigma_{2}^{2})$ (if $p_{0} = 1$) have identically zero score and are unidentified under the null, rendering the Fisher information matrix singular.

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 479-479; manuscript p. 204.

**Note (references).** (1) Andrews, Donald W. K. (1999): “Estimation when a parameter is on a boundary,” *Econometrica*, 67, 1341-1383. · [DOI 10.1111/1468-0262.00082](https://doi.org/10.1111/1468-0262.00082) (2) Chernoff, Herman (1954): “On the distribution of the likelihood ratio,” *The Annals of Mathematical Statistics*, 25, 573-578. · [DOI 10.1214/aoms/1177728725](https://doi.org/10.1214/aoms/1177728725) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (10.8 exponential information equality)

**Depends on:** Definition (10.7 efficient score), Definition 10.6, Definition 10.7

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. We know that $\mathbb{E}[X]=\lambda_{0}$ and $\operatorname{var}[X]=\lambda_{0}^{2}$. The log density is $\log (x \mid \theta)=$ $-\log (\lambda)-x / \lambda$ with expectation $\ell(\lambda)=-\log (\lambda)-\lambda_{0} / \lambda$. The derivative and second derivative of the log density are

$$
    \begin{aligned}
    \frac{d}{d \lambda} \log f(x \mid \lambda) & =-\frac{1}{\lambda}+\frac{x}{\lambda^{2}} \cr
    \frac{d^{2}}{d \lambda^{2}} \log f(x \mid \lambda) & =\frac{1}{\lambda^{2}}-2 \frac{x}{\lambda^{3}} .
    \end{aligned}
$$

The efficient score is the first derivative evaluated at $X$ and $\lambda_{0}$

$$
    S=\frac{d}{d \lambda} \log f\left(X \mid \lambda_{0}\right)=-\frac{1}{\lambda_{0}}+\frac{X}{\lambda_{0}^{2}} .
$$

It has expectation

$$
    \mathbb{E}[S]=-\frac{1}{\lambda_{0}}+\frac{\mathbb{E}[S]}{\lambda_{0}^{2}}=-\frac{1}{\lambda_{0}}+\frac{\lambda_{0}}{\lambda_{0}^{2}}=0
$$

and variance

$$
    \operatorname{var}[S]=\operatorname{var}\left[-\frac{1}{\lambda_{0}}+\frac{X}{\lambda_{0}^{2}}\right]=\frac{1}{\lambda_{0}^{4}} \operatorname{var}[X]=\frac{\lambda_{0}^{2}}{\lambda_{0}^{4}}=\frac{1}{\lambda_{0}^{2}} .
$$

The expected Hessian is

$$
    \mathscr{H}_{\lambda}=-\frac{d^{2}}{d \lambda^{2}} \ell\left(\lambda_{0}\right)=-\frac{1}{\lambda_{0}^{2}}+2 \frac{\lambda_{0}}{\lambda_{0}^{3}}=\frac{1}{\lambda_{0}^{2}} .
$$

An alternative calculation is

$$
    \mathscr{H}_{\lambda}=\mathbb{E}\left[-\frac{d^{2}}{d \lambda^{2}} \log f\left(X \mid \lambda_{0}\right)\right]=-\frac{1}{\lambda_{0}^{2}}+2 \frac{\mathbb{E}[X]}{\lambda_{0}^{3}}=-\frac{1}{\lambda_{0}^{2}}+2 \frac{\lambda_{0}}{\lambda_{0}^{3}}=\frac{1}{\lambda_{0}^{2}} .
$$

Thus

$$
    \mathscr{I}_{\lambda}=\operatorname{var}[S]=\frac{1}{\lambda_{0}^{2}}=\mathscr{H}_{\lambda}
$$

and the information equality holds.

**Note (printed slip).** The introductory formula prints log(x ∣ θ) for the log density denoted log f(x ∣ λ) in the derivative displays.

**Note (printed slip).** In the display for E[S], the middle expression prints E[S]/λ₀²; read E[X]/λ₀².

**Note.** Section 10.8 Examples. Source passage: Ch_10/Ch_10.md, lines 507-552; manuscript p. 204-205.

---

### Example (10.8 normal variance information)

**Depends on:** Definition (10.7 efficient score), Definition 10.6, Definition 10.7

**Statement.**
**Example**: $X \sim \mathrm{~N}(0, \theta)$. We parameterize the variance as $\theta$ rather than $\sigma^{2}$ so that it is notationally easier to take derivatives. We know $\mathbb{E}[X]=0$ and $\operatorname{var}[X]=\mathbb{E}\left[X^{2}\right]=\theta_{0}$. The log density is

$$
    \log f(x \mid \theta)=-\frac{1}{2} \log (2 \pi)-\frac{1}{2} \log (\theta)-\frac{x^{2}}{2 \theta}
$$

with expectation

$$
    \ell(\theta)=-\frac{1}{2} \log (2 \pi)-\frac{1}{2} \log (\theta)-\frac{\theta_{0}}{2 \theta},
$$

and with first and second derivatives

$$
    \begin{aligned}
    & \frac{d}{d \theta} \log f(x \mid \theta)=-\frac{1}{2 \theta}+\frac{x^{2}}{2 \theta^{2}}=\frac{x^{2}-\theta}{2 \theta^{2}} \cr
    & \frac{d^{2}}{d \theta^{2}} \log f(x \mid \theta)=\frac{1}{2 \theta^{2}}-\frac{x^{2}}{\theta^{3}}=\frac{\theta-2 x^{2}}{2 \theta^{3}} .
    \end{aligned}
$$

The efficient score is

$$
    S=\frac{d}{d \theta} \log f\left(X \mid \theta_{0}\right)=\frac{X^{2}-\theta_{0}}{2 \theta_{0}^{2}} .
$$

It has mean

$$
    \mathbb{E}[S]=\mathbb{E}\left[\frac{X^{2}-\theta_{0}}{2 \theta_{0}^{2}}\right]=0
$$

and variance

$$
    \operatorname{var}[S]=\frac{\mathbb{E}\left[\left(X^{2}-\theta_{0}\right)^{2}\right]}{4 \theta_{0}^{4}}=\frac{\mathbb{E}\left[X^{4}-2 X^{2} \theta_{0}+\theta_{0}^{2}\right]}{4 \theta_{0}^{4}}=\frac{3 \theta_{0}^{2}-2 \theta_{0}^{2}+\theta_{0}^{2}}{4 \theta_{0}^{4}}=\frac{1}{2 \theta_{0}^{2}} .
$$

The expected Hessian is

$$
    \mathscr{H}_{\theta}=-\frac{d^{2}}{d \theta^{2}} \ell\left(\theta_{0}\right)=-\frac{1}{2 \theta_{0}^{2}}+\frac{\theta_{0}}{\theta_{0}^{3}}=\frac{1}{2 \theta_{0}^{2}} .
$$

Equivalently it can be found by calculating

$$
    \mathscr{H}_{\theta}=\mathbb{E}\left[-\frac{d^{2}}{d \theta^{2}} \log f\left(X \mid \theta_{0}\right)\right]=\mathbb{E}\left[\frac{2 X^{2}-\theta_{0}}{2 \theta_{0}^{3}}\right]=\frac{1}{2 \theta_{0}^{2}} .
$$

Thus

$$
    \mathscr{I}_{\theta}=\operatorname{var}[S]=\frac{1}{2 \theta_{0}^{2}}=\mathscr{H}_{\theta}
$$

and the information equality holds.

**Note.** Section 10.8 Examples. Source passage: Ch_10/Ch_10.md, lines 554-611; manuscript p. 205-206.

---

### Example (10.8 double exponential information)

**Depends on:** Definition (10.7 efficient score), Definition 10.6, Definition 10.7, Theorem A.22

**Statement.**
**Example**: $X \sim 2^{-1} \exp (-\vert x-\theta\vert)$ for $x \in \mathbb{R}$. The log density is $\log f(x \mid \theta)=-\log (2)-\vert x-\theta\vert$. The derivative of the log density is

$$
    \frac{d}{d \theta} \log f(x \mid \theta)=\operatorname{sgn}(x-\theta) .
$$

The second derivative does not exist at $x=\theta$. The efficient score is the first derivative evaluated at $X$ and $\theta_{0}$

$$
    S=\frac{d}{d \theta} \log f\left(X \mid \theta_{0}\right)=\operatorname{sgn}\left(X-\theta_{0}\right) .
$$

Since $X$ is symmetrically distributed about $\theta_{0}$ and $S^{2}=1$ we deduce that $\mathbb{E}[S]=0$ and $\mathbb{E}\left[S^{2}\right]=1$. The expected log-density is

$$
    \begin{aligned}
    \ell(\theta) & =-\log (2)-\mathbb{E}\vert X-\theta\vert \cr
    & =-\log (2)-\int_{-\infty}^{\infty}\vert x-\theta\vert f\left(x \mid \theta_{0}\right) d x \cr
    & =-\log (2)+\int_{-\infty}^{\theta}(x-\theta) f\left(x \mid \theta_{0}\right) d x-\int_{\theta}^{\infty}(x-\theta) f\left(x \mid \theta_{0}\right) d x .
    \end{aligned}
$$

By the Leibniz Rule (Theorem A.22)

$$
    \begin{aligned}
    \frac{d}{d \theta} \ell(\theta) & =(\theta-\theta) f\left(x \mid \theta_{0}\right)-\int_{-\infty}^{\theta} f\left(x \mid \theta_{0}\right) d x-(\theta-\theta) f\left(x \mid \theta_{0}\right)+\int_{\theta}^{\infty} f\left(x \mid \theta_{0}\right) d x \cr
    & =1-2 F\left(\theta \mid \theta_{0}\right) .
    \end{aligned}
$$

The expected Hessian is

$$
    \mathscr{H}_{\theta}=-\frac{d^{2}}{d \theta^{2}} \ell\left(\theta_{0}\right)=-\frac{d}{d \theta}\left(1-2 F\left(\theta \mid \theta_{0}\right)\right)=2 f\left(x_{0} \mid \theta_{0}\right)=1 .
$$

Hence

$$
    \mathscr{I}_{\theta}=\operatorname{var}[S]=1=\mathscr{H}_{\theta}
$$

and the information equality holds.

**Note (printed slip).** In the Leibniz-rule display for (d/dθ)ℓ(θ), both boundary terms are printed as (θ − θ)f(x ∣ θ₀); read (θ − θ)f(θ ∣ θ₀).

**Note (printed slip).** In the display for H_θ, 2f(x₀ ∣ θ₀) is printed; read 2f(θ₀ ∣ θ₀).

**Note (addendum).** Mathematical completion: Here $\frac{d}{d\theta}\log f(x \mid \theta) = \operatorname{sgn}(x - \theta)$ holds for $x \ne \theta$ (hence $P_{\theta_{0}}$-almost surely) and $S^{2} = \mathbb{1}\{X \ne \theta_{0}\} = 1$ holds $P_{\theta_{0}}$-almost surely since $\mathbb{P}_{\theta_{0}}(X = \theta_{0}) = 0$. Because Appendix A states `Theorem A.22` on finite intervals $[a(\theta), b(\theta)]$ whereas the split integrals run over $(-\infty, \theta)$ and $(\theta, \infty)$, justify differentiating $\ell(\theta)$ directly via `Theorem A.19` (First Fundamental Theorem of Calculus): since $x \mapsto f(x \mid \theta_{0})$ and $x \mapsto x f(x \mid \theta_{0})$ are continuous and integrable on $\mathbb{R}$, writing $\int_{-\infty}^{\theta}(x - \theta)f(x \mid \theta_{0})\,dx = \int_{-\infty}^{\theta} x f(x \mid \theta_{0})\,dx - \theta F(\theta \mid \theta_{0})$ and differentiating by the product rule gives $\theta f(\theta \mid \theta_{0}) - F(\theta \mid \theta_{0}) - \theta f(\theta \mid \theta_{0}) = -F(\theta \mid \theta_{0})$, and analogously $-\frac{d}{d\theta}\int_{\theta}^{\infty}(x - \theta)f(x \mid \theta_{0})\,dx = 1 - F(\theta \mid \theta_{0})$, summing to $1 - 2F(\theta \mid \theta_{0})$. Note that while $\mathscr{I}_{\theta} = \mathscr{H}_{\theta} = -\ell''(\theta_{0}) = 1$ holds (consistent with DQM regularity in van der Vaart (1998, Example 7.8) and van der Vaart (1998, Theorem 5.39)), the single-observation Hessian formula of `Result (10.7 expected single-observation Hessian)` fails here because $-\frac{d^{2}}{d\theta^{2}}\log f(X \mid \theta_{0}) = 0$ $P_{\theta_{0}}$-a.s. (its distributional derivative is the Dirac mass $2\delta_{0}(X - \theta_{0})$).

**Note.** Section 10.8 Examples. Source passage: Ch_10/Ch_10.md, lines 613-656; manuscript p. 206.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (10.10 exponential scale efficiency)

**Depends on:** Example (10.3 exponential likelihood maximization), Example (10.8 exponential information equality), Definition 10.8, Definition 10.9

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. We have calculated that $\mathscr{I}_{\lambda}=\lambda^{-2}$. Thus the Cramér-Rao lower bound is $\lambda^{2} / n$. We have also found that the MLE for $\theta$ is $\widehat{\theta}=\bar{X}_{n}$. This is an unbiased estimator and $\operatorname{var}\left[\bar{X}_{n}\right]=n^{-1} \operatorname{var}[X]=\lambda^{2} / n$ which equals the CRLB. Thus this MLE is Cramér-Rao efficient.

**Note (printed slip).** In 'the MLE for θ is θ̂ = X̄ₙ', read λ and λ̂ for θ and θ̂.

**Note.** Section 10.10 Examples. Source passage: Ch_10/Ch_10.md, lines 676-676; manuscript p. 207.

---

### Example (10.10 normal mean efficiency)

**Depends on:** Example (10.6 normal mean), Theorem 10.5, Definition 10.8, Definition 10.9

**Statement.**
**Example**: $X \sim \mathrm{~N}\left(\mu, \sigma^{2}\right)$ with known $\sigma^{2}$. We first calculate the information. The second derivative of the log density is

$$
    \frac{d^{2}}{d \mu^{2}} \log f(x \mid \mu)=\frac{d^{2}}{d \mu^{2}}\left(-\frac{1}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{(x-\mu)^{2}}{2 \sigma^{2}}\right)=-\frac{1}{\sigma^{2}} .
$$

Hence $\mathscr{I}_{\mu}=\sigma^{-2}$. Thus the CRLB is $\sigma^{2} / n$. The MLE is $\widehat{\mu}=\bar{X}_{n}$ which is unbiased and has variance $\operatorname{var}[\widehat{\mu}]=$ $\sigma^{2} / n$ which equals the CRLB. Hence this MLE is Cramér-Rao efficient.

**Note.** Section 10.10 Examples. Source passage: Ch_10/Ch_10.md, lines 678-684; manuscript p. 207.

---

### Example (10.10 joint normal information)

**Depends on:** Theorem 10.5, Definition 10.8, Definition 10.9

**Statement.**
**Example**: $X \sim \mathrm{~N}\left(\mu, \sigma^{2}\right)$ with unknown $\mu$ and $\sigma^{2}$. We need to calculate the information matrix for the parameter vector $\theta=\left(\mu, \sigma^{2}\right)$. The log density is

$$
    \log f\left(x \mid \mu, \sigma^{2}\right)=-\frac{1}{2} \log (2 \pi)-\frac{1}{2} \log \sigma^{2}-\frac{(x-\mu)^{2}}{2 \sigma^{2}} .
$$

The first derivatives are

$$
    \begin{aligned}
    \frac{\partial}{\partial \mu} \log f\left(x \mid \mu, \sigma^{2}\right) & =\frac{x-\mu}{\sigma^{2}} \cr
    \frac{\partial}{\partial \sigma^{2}} \log f\left(x \mid \mu, \sigma^{2}\right) & =-\frac{1}{2 \sigma^{2}}+\frac{(x-\mu)^{2}}{2 \sigma^{4}} .
    \end{aligned}
$$

The second derivatives are

$$
    \begin{aligned}
    \frac{\partial^{2}}{\partial \mu^{2}} \log f\left(x \mid \mu, \sigma^{2}\right) & =-\frac{1}{\sigma^{2}} \cr
    \frac{\partial}{\partial\left(\sigma^{2}\right)^{2}} \log f\left(x \mid \mu, \sigma^{2}\right) & =\frac{1}{2 \sigma^{4}}-\frac{(x-\mu)^{2}}{\sigma^{6}} \cr
    \frac{\partial^{2}}{\partial \mu \partial \sigma^{2}} \log f\left(x \mid \mu, \sigma^{2}\right) & =-\frac{x-\mu}{2 \sigma^{4}} .
    \end{aligned}
$$

The expected Fisher information is

$$
    \mathscr{I}_{\theta}=\mathbb{E}\left[\begin{array}{cc}
    \frac{1}{\sigma^{2}} & \frac{X-\mu}{2 \sigma^{4}} \cr
    \frac{X-\mu}{2 \sigma^{4}} & \frac{(X-\mu)^{2}}{\sigma^{6}}-\frac{1}{2 \sigma^{4}}
    \end{array}\right]=\left(\begin{array}{cc}
    \frac{1}{\sigma^{2}} & 0 \cr
    0 & \frac{1}{2 \sigma^{4}}
    \end{array}\right) .
$$

The lower bound is

$$
    \operatorname{CRLB}=\left(n \mathscr{I}_{\theta}\right)^{-1}=\left(\begin{array}{cc}
    \sigma^{2} / n & 0 \cr
    0 & 2 \sigma^{4} / n
    \end{array}\right) .
$$

Two things are interesting about this result. First, the information matrix is diagonal. This means that the information for $\mu$ and $\sigma^{2}$ are unrelated. Second, the diagonal terms are identical to the CRLB from the simpler cases where $\sigma^{2}$ or $\mu$ is known.

Consider estimation of $\mu$. The CRLB is $\sigma^{2} / n$ which equals the variance of the sample mean. Thus the sample mean is Cramér-Rao efficient.

Now consider estimation of $\sigma^{2}$. The CRLB is $2 \sigma^{4} / n$. The moment estimator $\widehat{\sigma}^{2}$ (which equals the MLE) is biased. The unbiased estimator is $s^{2}=(n-1)^{-1} \sum_{i=1}^{n}\left(X_{i}-\bar{X}\right)^{2}$. In the normal sampling model this has the exact distribution $\sigma^{2} \chi_{n-1}^{2} /(n-1)$ which has variance

$$
    \operatorname{var}\left[s^{2}\right]=\operatorname{var}\left[\frac{\sigma^{2} \chi_{n-1}^{2}}{n-1}\right]=\frac{2 \sigma^{4}}{n-1}>\frac{2 \sigma^{4}}{n} .
$$

Thus the unbiased estimator is not Cramér-Rao efficient.

**Note (printed slip).** The second variance derivative is printed with ∂ in the numerator where the order requires ∂².

**Note (printed slip).** The mixed second derivative is printed as −(x − μ)/(2σ⁴); differentiating (x − μ)/σ² with respect to σ² gives −(x − μ)/σ⁴.

**Note (printed slip).** In the matrix for I_θ, both off-diagonal entries inside E[·] are printed as (X − μ)/(2σ⁴); read (X − μ)/σ⁴ (their expectation remains 0).

**Note (addendum).** Mathematical completion: Assumes $\sigma^{2} > 0$ and $n \ge 2$ (for $s^{2} = (n-1)^{-1}\sum_{i=1}^{n}(X_{i} - \bar{X}_{n})^{2}$ to be defined without division by zero, using $(n-1)s^{2}/\sigma^{2} \sim \chi_{n-1}^{2}$ from `Theorem 6.6` and $\operatorname{var}[\chi_{n-1}^{2}] = 2(n-1)$); compare Bickel, Klaassen, Ritov, and Wellner (1993, Example 2.4.1) and `hansen_2022_econometrics :: Result (5.14 normal regression information matrix)`. Moreover, not only does $s^{2}$ fail to attain $2\sigma^{4}/n$, *no* unbiased estimator $\widetilde{\sigma}^{2}$ of $\sigma^{2}$ can attain $2\sigma^{4}/n$ when $\mu$ is unknown (nor in linear regression, cf. `hansen_2022_econometrics :: Result (5.14 inefficiency of the unbiased variance estimator)`): by `Definition 10.9` and `Theorem 10.6`, attaining $\operatorname{var}[\widetilde{\sigma}^{2}] = 2\sigma^{4}/n$ would require $\widetilde{\sigma}^{2} - \sigma^{2} = (n/(2\sigma^{4}))^{-1}[S_{n}(\mu, \sigma^{2})]_{2} = n^{-1}\sum_{i=1}^{n}(X_{i} - \mu)^{2} - \sigma^{2}$ almost surely, which depends on the unknown nuisance parameter $\mu$ and therefore cannot equal any $\mu$-free statistic ($s^{2}$ is in fact the unique minimum-variance unbiased estimator of $\sigma^{2}$ by the Lehmann–Scheffé theorem, whereas the biased MLE $\widehat{\sigma}^{2} = \frac{n-1}{n}s^{2}$ has strictly smaller MSE $\frac{2n-1}{n^{2}}\sigma^{4} < \frac{2}{n-1}\sigma^{4}$ for all $n \ge 2$).

**Note.** Section 6.20 gives the distribution of the sample variance under normal sampling. Section 10.10 Examples. Source passage: Ch_10/Ch_10.md, lines 686-742; manuscript p. 207-208.

**Note (references).** (1) Bickel, Peter J., Chris A. J. Klaassen, Ya'acov Ritov, and Jon A. Wellner (1993): *Efficient and Adaptive Estimation for Semiparametric Models*, Johns Hopkins University Press; reprinted 1998, Springer. · [ISBN 0-8018-4541-6](https://openlibrary.org/isbn/0801845416) · [ISBN 0-387-98473-9 (1998 reprint)](https://openlibrary.org/isbn/0387984739) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (10.15 exponential standard errors)

**Depends on:** Example (10.3 exponential likelihood maximization), Example (10.8 exponential information equality), Definition (10.15 expected Hessian estimator), Definition (10.15 sample Hessian estimator), Definition (10.15 outer product estimator), Definition (10.15 asymptotic standard errors)

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. Recall that $\widehat{\lambda}=\bar{X}_{n}$, the first and second derivatives of the log density are $\frac{d}{d \lambda} \log f(x \mid \lambda)=-1 / \lambda+x / \lambda^{2}$ and $\frac{d^{2}}{d \lambda^{2}} \log f(x \mid \lambda)=1 / \lambda^{2}-2 x / \lambda^{3}$. We find

$$
    \begin{aligned}
    \widehat{\mathscr{H}}(\lambda) & =\frac{1}{n} \sum_{i=1}^{n}-\frac{\partial^{2}}{\partial \lambda^{2}} \log f\left(X_{i} \mid \lambda\right)=\frac{1}{n} \sum_{i=1}^{n}\left(-\frac{1}{\lambda^{2}}+\frac{2 X_{i}}{\lambda^{3}}\right)=-\frac{1}{\lambda^{2}}+\frac{2 \bar{X}_{n}}{\lambda^{3}} \cr
    \widehat{\mathscr{H}} & =-\frac{1}{\bar{X}_{n}^{2}}+\frac{2 \bar{X}_{n}}{\bar{X}_{n}^{3}}=\frac{1}{\bar{X}_{n}^{2}} .
    \end{aligned}
$$

Hence

$$
    \widehat{V}_{0}=\widehat{V}_{1}=\bar{X}_{n}^{2} .
$$

Also

$$
    \begin{aligned}
    \widehat{\mathscr{I}}(\lambda) & =\frac{1}{n} \sum_{i=1}^{n}\left(\frac{\partial}{\partial \lambda} \log f\left(X_{i} \mid \lambda\right)\right)^{2}=\frac{1}{n} \sum_{i=1}^{n}\left(\frac{X_{i}-\lambda}{\lambda^{2}}\right)^{2} \cr
    \widehat{\mathscr{I}} & =\widehat{\mathscr{I}}(\widehat{\lambda})=\frac{1}{n} \sum_{i=1}^{n}\left(\frac{X_{i}-\bar{X}}{\bar{X}_{n}^{2}}\right)^{2}=\frac{\widehat{\sigma}^{2}}{\bar{X}^{4}} .
    \end{aligned}
$$

Hence

$$
    \widehat{V}_{2}=\frac{\bar{X}^{4}}{\widehat{\sigma}^{2}} .
$$

A standard error for $\widehat{\lambda}$ is $s(\widehat{\theta})=n^{-1 / 2} \bar{X}_{n}$ if $\widehat{V}_{0}$ or $\widehat{V}_{1}$ is used, or $s(\widehat{\theta})=n^{-1 / 2} \bar{X}_{n}^{2} / \widehat{\sigma}$ if $s(\widehat{\theta})=n^{-1 / 2} \bar{X}_{n}$ if $\widehat{V}_{2}$ is used.

**Note (printed slip).** In the final sentence, s(θ̂) is printed for the standard error of λ̂; read s(λ̂).

**Note (printed slip).** In the final sentence, 'if s(θ̂) = n⁻¹ᐟ² X̄ₙ if V̂₂ is used' repeats the first formula by mistake; read simply 'if V̂₂ is used'.

**Note (addendum).** Mathematical completion: Finite-sample well-definedness requires $\bar{X}_{n} > 0$ (which holds with probability ${1}$ for all $n \ge 1$) for $\widehat{V}_{0}, \widehat{V}_{1}$ and additionally $\widehat{\sigma}^{2} = n^{-1}\sum_{i=1}^{n}(X_{i} - \bar{X}_{n})^{2} > 0$ for $\widehat{V}_{2} = \bar{X}_{n}^{4}/\widehat{\sigma}^{2}$ (which fails identically when $n = 1$, where $\widehat{\sigma}^{2} = 0$, in agreement with the general rank bound $n \ge m + 1 = 2$ of `Definition (10.15 outer product estimator)`, and holds with probability ${1}$ for all $n \ge 2$ under continuous exponential sampling; also note $\bar{X}$ and $\bar{X}_{n}$ denote the same sample mean).

**Note.** Section 10.15 Variance Estimation. Source passage: Ch_10/Ch_10.md, lines 939-969; manuscript p. 213.

---

### Example (10.17 hourly wage density)

**Depends on:** Definition (10.2 parametric model and parameter space), Definition 10.2

**Statement.**
For example, consider the density $f(x)$ of hourly wages as displayed in Figure 2.7. The shape of $f(x)$ is similar to a log-normal density, so we may choose to use the log-normal density $f(x \mid \theta)$ as a parametric family for hourly wages (and this indeed is a common choice in applied labor economics). However, while $f(x)$ appears close to log-normal, there are differences. Consequently, it is correct to describe the log-normal parametric model as mis-specified.

Despite being mis-specified a parametric model can be a good approximation to a given density function. Once again, the density of hourly wages in Figure 2.7 is reasonably close to a log-normal density, so it seems reasonable to use the log-normal as an approximating model.

**Note.** Section 10.17 Approximating Models. Source passage: Ch_10/Ch_10.md, lines 1010-1012; manuscript p. 214.

---

### Example (10.17 fitting log-normal wages)

**Depends on:** Example (10.17 hourly wage density), Definition 10.12, Theorem 10.14

**Statement.**
For example, to estimate the parameters of a log-normal approximating model, we estimate the log-normal distribution, which is identical to fitting a normal model to the logarithm. This produces the best-fitting log-normal density function in the sense of minimizing the Kullback-Leibler divergence.

**Note (addendum).** Mathematical completion: Assume $X_{i} > 0$ a.s. For $(\mu, \sigma^{2}) \in \mathbb{R} \times (0, \infty)$ and $Y_{i} := \log X_{i}$, the log-normal log-density decomposes via the change-of-variables Jacobian $d y/d x = 1/x$ (`Theorem 2.2`) as $\log f(X_{i} \mid \mu, \sigma^{2}) = -\log X_{i} - \frac{1}{2}\log(2\pi\sigma^{2}) - \frac{(Y_{i} - \mu)^{2}}{2\sigma^{2}} = -\log X_{i} + \log \phi_{\mu,\sigma^{2}}(Y_{i})$. Since $-\sum_{i=1}^{n}\log X_{i}$ does not depend on $(\mu, \sigma^{2})$, maximizing $\ell_{n}(\mu, \sigma^{2})$ is algebraically identical to normal MLE on $\{Y_{1}, \dots, Y_{n}\}$ (yielding $\widehat{\mu} = \bar{Y}_{n}$ and $\widehat{\sigma}^{2} = n^{-1}\sum_{i=1}^{n}(Y_{i} - \bar{Y}_{n})^{2}$ whenever the $Y_{i}$ are not all equal). At the population level, assuming $\mathbb{E}[(\log X)^{2}] < \infty$ and $\operatorname{var}[\log X] > 0$, maximizing $\ell(\mu, \sigma^{2}) = -\mathbb{E}[\log X] - \frac{1}{2}\log(2\pi\sigma^{2}) - \frac{\operatorname{var}[\log X] + (\mathbb{E}[\log X] - \mu)^{2}}{2\sigma^{2}}$ (and, when $\int_{0}^{\infty} f(x)\vert\log f(x)\vert\,dx < \infty$, minimizing $\operatorname{KLIC}(f, f_{\mu,\sigma^{2}})$ via `Theorem 10.14`) yields the unique pseudo-true parameters $\mu_{0} = \mathbb{E}[\log X]$ and $\sigma_{0}^{2} = \operatorname{var}[\log X]$.

**Note.** Section 10.17 Approximating Models. Source passage: Ch_10/Ch_10.md, lines 1045-1045; manuscript p. 215.

---

### Example (10.19 robust exponential variance)

**Depends on:** Example (10.15 exponential standard errors), Definition (10.19 robust covariance and standard errors)

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. We found earlier that the MLE is $\widehat{\lambda}=\bar{X}_{n}, \widehat{\mathscr{H}}=1 / \bar{X}_{n}^{2}$, and $\widehat{\mathscr{I}}=\widehat{\sigma}^{2} / \bar{X}^{4}$. It follows that the robust variance estimator is $\widehat{V}=\widehat{\mathscr{H}}^{-2} \widehat{\mathscr{I}}=\bar{X}_{n}^{4} \widehat{\sigma}^{2} / \bar{X}^{4}=\widehat{\sigma}^{2}$.

The lesson is that in the exponential model while the classical Hessian-based estimator for the asymptotic variance is $\bar{X}_{n}^{2}$, when we allow for potential mis-specification the estimator for the asymptotic variance is $\widehat{\sigma}^{2}$. The Hessian-based estimator exploits the knowledge that the variance of $X$ is $\lambda^{2}$, while the robust estimator does not make this information.

**Note (addendum).** Mathematical completion: Under any data-generating distribution on $[0, \infty)$ with $\lambda_{0} := \mathbb{E}[X] > 0$ and $\sigma^{2} := \operatorname{var}[X] < \infty$, the exponential QMLE $\widehat{\lambda} = \bar{X}_{n}$ has pseudo-true parameter $\lambda_{0}$ (Gourieroux, Monfort, and Trognon (1984, Theorem 1)), $\mathscr{H}_{\lambda} = \lambda_{0}^{-2}$, $\mathscr{I}_{\lambda} = \mathbb{E}[(X - \lambda_{0})^{2}/\lambda_{0}^{4}] = \sigma^{2}/\lambda_{0}^{4}$, and sandwich asymptotic variance $V = \mathscr{H}_{\lambda}^{-2}\mathscr{I}_{\lambda} = \sigma^{2}$, matching the direct CLT $\sqrt{n}(\bar{X}_{n} - \lambda_{0}) \xrightarrow{d} \mathrm{N}(0, \sigma^{2})$ (`Theorem 8.4`) and estimated consistently by $\widehat{V} = \widehat{\sigma}^{2}$ (forming the intermediate quantities $\widehat{\mathscr{H}}$ and $\widehat{\mathscr{I}}$ requires $\bar{X}_{n} > 0$, while $\bar{X}$ and $\bar{X}_{n}$ denote the same sample mean; in the final sentence, read 'make use of this information').

**Note.** Section 10.19 Variance Estimation under Mis-Specification. Source passage: Ch_10/Ch_10.md, lines 1084-1086; manuscript p. 216.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471)

---

### Example (10.19 robust normal variance)

**Depends on:** Example (10.8 normal variance information), Definition (10.19 robust covariance and standard errors)

**Statement.**
**Example**: $X \sim \mathrm{~N}\left(0, \sigma^{2}\right)$. We found earlier that the MLE for $\widehat{\sigma}^{2}$ is $\widehat{\sigma}^{2}=n^{-1} \sum_{i=1}^{n} X_{i}^{2}, \frac{d}{d \sigma^{2}} \log f\left(x \mid \sigma^{2}\right)=$ $\left(x^{2}-\sigma^{2}\right) / 2 \sigma^{4}$, and $\frac{d^{2}}{d\left(\sigma^{2}\right)^{2}} \log f\left(x \mid \sigma^{2}\right)=\left(\sigma^{2}-2 x^{2}\right) / 2 \sigma^{6}$. Hence

$$
    \widehat{\mathscr{H}}=\frac{1}{n} \sum_{i=1}^{n} \frac{-\widehat{\sigma}^{2}+2 X_{i}^{2}}{2 \widehat{\sigma}^{6}}=\frac{1}{2 \widehat{\sigma}^{4}}
$$

and

$$
    \widehat{\mathscr{I}}=\frac{1}{n} \sum_{i=1}^{n}\left(\frac{X_{i}^{2}-\widehat{\sigma}^{2}}{2 \widehat{\sigma}^{4}}\right)^{2}=\frac{\widehat{v}^{2}}{4 \widehat{\sigma}^{8}}
$$

where

$$
    \widehat{v}^{2}=\frac{1}{n} \sum_{i=1}^{n}\left(X_{i}^{2}-\widehat{\sigma}^{2}\right)^{2}=\widehat{\operatorname{var}\left[X_{i}^{2}\right]} .
$$

It follows that the Hessian variance estimator is $\widehat{V}_{1}=\widehat{\mathscr{H}}^{-1}=2 \widehat{\sigma}^{4}$, the outer product estimator is $\widehat{V}_{2}=$ $\widehat{\mathscr{I}}^{-1}=4 \widehat{\sigma}^{8} / \widehat{v}^{2}$, and the robust variance estimator is $\widehat{V}=\widehat{\mathscr{H}}^{-2} \widehat{\mathscr{I}}=\widehat{v}^{2}$.

The lesson is that the classical Hessian estimator $2 \widehat{\sigma}^{4}$ uses the assumption that $\mathbb{E}\left[X^{4}\right]=3 \sigma^{4}$. The robust estimator does not use this assumption and uses the direct estimator of the variance of $X^{2}$.

**Note (printed slip).** In 'the MLE for σ̂² is σ̂² = ...', read 'the MLE for σ² is σ̂² = ...'.

**Note (addendum).** Mathematical completion: Forming $\widehat{\mathscr{H}}, \widehat{\mathscr{I}}$, and $\widehat{V}_{1}$ requires $\widehat{\sigma}^{2} > 0$, and forming $\widehat{V}_{2} = 4\widehat{\sigma}^{8}/\widehat{v}^{2}$ additionally requires $\widehat{v}^{2} > 0$ (hence $n \ge 2$ with $X_{i}^{2}$ not all identical), whereas $\widehat{V} = \widehat{v}^{2}$ is well-defined for all $n \ge 1$. Under any true distribution with $\sigma_{0}^{2} := \mathbb{E}[X^{2}] > 0$ and $\mathbb{E}[X^{4}] < \infty$ (not necessarily zero-mean or normal), $\widehat{\sigma}^{2} = n^{-1}\sum_{i=1}^{n} X_{i}^{2}$ has pseudo-true parameter $\sigma_{0}^{2}$, sandwich asymptotic variance $V = (2\sigma_{0}^{4})^{2}(\operatorname{var}[X^{2}]/(4\sigma_{0}^{8})) = \operatorname{var}[X^{2}]$ (which collapses to $2\sigma_{0}^{4}$ iff $\mathbb{E}[X^{4}] = 3\sigma_{0}^{4}$, i.e., zero excess fourth-moment kurtosis relative to $\mathrm{N}(0, \sigma_{0}^{2})$, cf. `hansen_2022_econometrics :: Definition (11.9 Gaussian maximum likelihood estimator)`), and $\widehat{V} = \widehat{v}^{2} \xrightarrow{p} \operatorname{var}[X^{2}]$ by `Theorem 7.4` and `Theorem 7.7`.

**Note.** Section 10.19 Variance Estimation under Mis-Specification. Source passage: Ch_10/Ch_10.md, lines 1088-1108; manuscript p. 216-217.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
