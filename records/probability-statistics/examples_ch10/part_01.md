[Probability and Statistics: records](../README.md) / [`examples_ch10`](../examples_ch10.md) / part 1 of 2

### Example (10.2 normal parametric family)

**Depends on:** Definition (10.2 parametric model and parameter space)

**Statement.**
For example, one parametric model is $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$, which has density $f\left(x \mid \mu, \sigma^{2}\right)=\sigma^{-1} \phi((x-\mu) / \sigma)$. The parameters are $\mu \in ℝ$ and $\sigma^{2}\gt0$.

**Note.** Section 3.12 defines the standard normal density φ. Section 10.2 Parametric Model. Source passage: Ch_10/Ch_10.md, lines 15-15; manuscript p. 192.

---

### Example (10.2 exponential parametric family)

**Depends on:** Definition (10.2 parametric model and parameter space)

**Statement.**
As another example, a parametric model is that $X$ is exponentially distributed with density $f(x \mid \lambda)=$ $\lambda^{-1} \exp (-x / \lambda)$ and parameter ${\lambda\gt0}$.

**Note (addendum).** Mathematical completion: The exponential density on $(ℝ, ℬ(ℝ))$ with Lebesgue dominating measure requires the explicit non-negative support indicator $x \ge 0$, i.e., $f(x \mid \lambda) = \lambda^{-1}\exp(-x/\lambda)\mathbb{1}\lbrace x \ge 0\rbrace$ for $x \in ℝ$ and $\lambda \in \Theta = (0, \infty)$, so that $\int _ {-\infty}^{\infty} f(x \mid \lambda)\thinspace dx = \int _ {0}^{\infty} \lambda^{-1}\exp(-x/\lambda)\thinspace dx = 1$ and the support $[0, \infty)$ does not depend on $\lambda$.

**Note.** Section 10.2 Parametric Model. Source passage: Ch_10/Ch_10.md, lines 17-17; manuscript p. 192.

---

### Example (10.2 exponential specification)

**Depends on:** Definition 10.2

**Statement.**
For example, suppose the true density is $f(x)=2 e^{-2 x}$. The exponential model $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$ is a correctly specific model with $\lambda _ {0}=1 / 2$. The gamma model is also correctly specified with $\beta _ {0}=1 / 2$ and $\alpha _ {0}=1$. The lognormal model, in contrast, is mis-specified as there are no parameters such that the lognormal density equals $f(x)=2 e^{-2 x}$.

**Note (printed slip).** For f(x) = 2e⁻²ˣ, the text prints β₀ = 1/2; under the book's gamma rate parameterization f(x ∣ α, β) = β^α Γ(α)⁻¹ x^(α−1) exp(−xβ) (Section 3.17 and Exercise 10.11), read β₀ = 2.

**Note (addendum).** Mathematical completion: Both densities are supported on $(0, \infty)$ (with $f(x) = 2e^{-2x}\mathbb{1}\lbrace x \gt 0\rbrace$). To prove rigorously that the log-normal family is mis-specified ($P _ {\mu,\sigma^{2}} \ne P _ {0}$ for all $(\mu, \sigma^{2}) \in ℝ \times (0, \infty){}$), observe that the log-normal density $g _ {\mu,\sigma^{2}}(x) = (x\sigma\sqrt{2\pi})^{-1}\exp(-(\log x - \mu)^{2}/(2\sigma^{2}))$ on $(0, \infty)$ satisfies $\lim _ {x \downarrow 0} g _ {\mu,\sigma^{2}}(x) = 0$, whereas $\lim _ {x \downarrow 0} 2e^{-2x} = 2$; by continuity on $(0, \infty)$, $\lbrace x \gt 0 : g _ {\mu,\sigma^{2}}(x) \lt 1 \lt 2e^{-2x}\rbrace$ contains a non-empty open interval $(0, \delta)$ of positive Lebesgue measure, so $g _ {\mu,\sigma^{2}} \ne f$ in $L^{1}$.

**Note.** Section 10.2 Parametric Model. Source passage: Ch_10/Ch_10.md, lines 33-33; manuscript p. 193.

---

### Example (10.2 normal mixture identification)

**Depends on:** Definition 10.2

**Statement.**
As another example suppose that the true density is $f(x)=\phi(x)$. In this case correctly specified models include the normal and the student t, but not, for example, the logistic. Consider the mixture of normals model $f\left(x \mid p, \mu _ {1}, \sigma _ {1}^{2}, \mu _ {2}, \sigma _ {2}^{2}\right)=p \phi _ {\sigma _ {1}}\left(x-\mu _ {1}\right)+(1-p) \phi _ {\sigma _ {2}}\left(x-\mu _ {2}\right)$. This includes $\phi(x)$ as a special case so it is a correct model, but the "true" parameter is not unique. True parameter values include $\left(p, \mu _ {1}, \sigma _ {1}^{2}, \mu _ {2}, \sigma _ {2}^{2}\right)=(p, 0,1,0,1)$ for any $p,\left(1,0,1, \mu _ {2}, \sigma _ {2}^{2}\right)$ for any $\mu _ {2}$ and $\sigma _ {2}^{2}$, and $\left(0, \mu _ {1}, \sigma _ {1}^{2}, 0,1\right)$ for any $\mu _ {1}$ and $\sigma _ {1}^{2}$. Thus while this model is correct it does not meet the above definition of correctly specified.

**Note (addendum).** Mathematical completion: For any finite degrees-of-freedom parameter $\nu \in (0, \infty)$, the Student $t _ {\nu}$ density $f(x \mid \nu) = \frac{\Gamma((\nu+1)/2)}{\sqrt{\nu\pi}\thinspace\Gamma(\nu/2)}(1 + x^{2}/\nu)^{-(\nu+1)/2}$ has polynomial tails and $𝔼 _ {\nu}[\vert X\vert^{\nu}] = +\infty$, whereas $\phi(x)$ has finite moments of all orders, so $f(\cdot \mid \nu) \ne \phi$ in $L^{1}$ for every finite $\nu \in (0, \infty)$; $\phi$ belongs to the Student $t$ family only if $\Theta$ is compactified to include the boundary limit $\nu = +\infty$ (equivalently reparameterized by $\theta = 1/\nu \in [0, \infty)$ with $\theta _ {0} = 0 \in \partial\Theta$). For the logistic family $g(x \mid \mu, s) = s^{-1}e^{-(x-\mu)/s}/(1 + e^{-(x-\mu)/s})^{2}$ ($s \gt 0$), mis-specification follows from tail decay: $\lim _ {\vert x\vert\to\infty} x^{-2}\log \phi(x) = -1/2$, whereas $\lim _ {\vert x\vert\to\infty} x^{-2}\log g(x \mid \mu, s) = 0$ since $\log g(x \mid \mu, s) \sim -\vert x\vert/s$. Finally, in the two-component normal mixture, even when $(\mu _ {1}, \sigma _ {1}^{2}) \ne (\mu _ {2}, \sigma _ {2}^{2})$ and $p \in (0, 1)$, global point identification still fails on $(0,1) \times ℝ \times (0,\infty) \times ℝ \times (0,\infty)$ due to label switching $(p, \mu _ {1}, \sigma _ {1}^{2}, \mu _ {2}, \sigma _ {2}^{2}) \mapsto (1-p, \mu _ {2}, \sigma _ {2}^{2}, \mu _ {1}, \sigma _ {1}^{2})$ unless an ordering constraint such as $\mu _ {1} \lt \mu _ {2}$ (or $p \gt 1/2$) is imposed.

**Note.** Section 3.14 describes the normal as the limiting Student t distribution as the degrees of freedom tend to infinity. Section 3.25 gives the normal-mixture notation. Section 10.2 Parametric Model. Source passage: Ch_10/Ch_10.md, lines 35-35; manuscript p. 193.

---

### Example (10.3 exponential likelihood maximization)

**Depends on:** Definition 10.3, Definition 10.4

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. The likelihood function is

$$
    L _ {n}(\lambda)=\prod _ {i=1}^{n}\left(\frac{1}{\lambda} \exp \left(-\frac{X _ {i}}{\lambda}\right)\right)=\frac{1}{\lambda^{n}} \exp \left(-\frac{n \bar{X} _ {n}}{\lambda}\right) .
$$

The first order condition for maximization is

$$
    0=\frac{d}{d \lambda} L _ {n}(\lambda)=-n \frac{1}{\lambda^{n+1}} \exp \left(-\frac{n \bar{X} _ {n}}{\lambda}\right)+\frac{1}{\lambda^{n}} \exp \left(-\frac{n \bar{X} _ {n}}{\lambda}\right) \frac{n \bar{X} _ {n}}{\lambda^{2}} .
$$

Cancelling the common terms and solving we find the unique solution which is the MLE for $\lambda$ :

$$
    \widehat{\lambda}=\bar{X} _ {n} .
$$

This likelihood function is displayed in Figure 10.1(a) for $\bar{X} _ {n}=2$. The maximizer as marked is the MLE $\widehat{\lambda}$.

**Note (addendum).** Mathematical completion: Maximizing over $\lambda \in \Theta = (0, \infty)$ requires $X _ {i} \ge 0$ for all $i$ and $\bar{X} _ {n} \gt 0$, which hold with probability ${1}$ under continuous exponential sampling on $(0, \infty)$ for every $n \ge 1$ (whereas if $\bar{X} _ {n} = 0$, $L _ {n}(\lambda) = \lambda^{-n} \to +\infty$ as ${\lambda \downarrow 0}$ and no maximizer exists in $(0, \infty){}$). Moreover, factoring $\frac{d}{d\lambda}L _ {n}(\lambda) = \lambda^{-(n+2)}\exp(-n\bar{X} _ {n}/\lambda)n(\bar{X} _ {n} - \lambda)$ shows that $L _ {n}'(\lambda) \gt 0$ on $(0, \bar{X} _ {n})$ and $L _ {n}'(\lambda) \lt 0$ on $(\bar{X} _ {n}, \infty)$, which directly certifies $\widehat{\lambda} = \bar{X} _ {n}$ as the unique global maximizer on $(0, \infty)$.

**Note.** The sample mean is defined in Section 6.5. Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 75-93; manuscript p. 194.

---

### Example (10.3 exponential log likelihood)

**Depends on:** Definition 10.5

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. The log-density is $\log f(x \mid \lambda)=-\log \lambda-x / \lambda$. The log-likelihood function is

$$
    \ell _ {n}(\lambda) \equiv \log L _ {n}(\lambda)=\sum _ {i=1}^{n}\left(-\log \lambda-\frac{X _ {i}}{\lambda}\right)=-n \log \lambda-\frac{n \bar{X} _ {n}}{\lambda} .
$$

**Note (addendum).** Mathematical completion: Evaluating $\log f(X _ {i} \mid \lambda) = -\log\lambda - X _ {i}/\lambda$ requires $\lambda \in (0, \infty)$ and $X _ {i} \ge 0$ for all $i = 1, \dots, n$ (under `Example (10.2 exponential parametric family)`, if $X _ {i} \lt 0$ for any $i$ then $f(X _ {i} \mid \lambda) = 0$ and $\ell _ {n}(\lambda) = -\infty$).

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 105-109; manuscript p. 194.

---

### Example (10.3 Bernoulli log likelihood)

**Depends on:** Definition 10.5

**Statement.**
**Example**: $\pi(x \mid p)=p^{x}(1-p)^{1-x}$. The log mass function is $\log \pi(x)=x \log p+(1-x) \log (1-p)$. The log-likelihood function is

$$
    \ell _ {n}(p)=\sum _ {i=1}^{n} X _ {i} \log p+\left(1-X _ {i}\right) \log (1-p)=n \bar{X} _ {n} \log p+n\left(1-\bar{X} _ {n}\right) \log (1-p) .
$$

**Note (addendum).** Mathematical completion: Assumes binary observations $X _ {i} \in \lbrace0, 1\rbrace$ ($i = 1, \dots, n$) and interior parameter $p \in (0, 1)$ so $\log p$ and $\log(1 - p)$ are finite (extending to $p \in [0, 1]$ under $0\log 0 := 0$ and $1\log 0 := -\infty$; in the intermediate sum, read $\sum _ {i=1}^{n}(X _ {i}\log p + (1 - X _ {i})\log(1 - p))$ with both terms inside the summation); compare `hansen_2022_econometrics :: Definition (25.5 binary choice log-likelihood and MLE)`.

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 111-115; manuscript p. 194.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (10.3 exponential likelihood curvature)

**Depends on:** Example (10.3 exponential log likelihood), Theorem 10.1

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. The first order condition is

$$
    0=\frac{d}{d \lambda} \ell _ {n}(\lambda)=-\frac{n}{\lambda}+\frac{n \bar{X} _ {n}}{\lambda^{2}} .
$$

The unique solution is $\widehat{\lambda}=\bar{X} _ {n}$. The second order condition is

$$
    \frac{d^{2}}{d \lambda^{2}} \ell _ {n}(\widehat{\lambda})=\frac{n}{\widehat{\lambda}^{2}}-2 \frac{n \bar{X} _ {n}}{\widehat{\lambda}^{3}}=-\frac{n}{\bar{X} _ {n}^{2}}\lt0 .
$$

This verifies that $\widehat{\lambda}$ is a maximizer rather than a minimizer. This log-likelihood function is displayed in Figure 10.1(b) for $\bar{X} _ {n}=2$. The maximizer as marked is the MLE $\widehat{\lambda}$, and equals the maximizer in panel (a). You can see that the likelihood $L _ {n}(\lambda)$ in panel (a) and log-likelihood $\ell _ {n}(\lambda)$ in panel (b) have similar shapes.

**Note (addendum).** Mathematical completion: Assuming $\bar{X} _ {n} \gt 0$ (which holds almost surely), note that $\ell _ {n}(\lambda) = -n\log\lambda - n\bar{X} _ {n}/\lambda$ is *not* globally concave on $(0, \infty)$ because $\frac{d^{2}}{d\lambda^{2}}\ell _ {n}(\lambda) = \frac{n}{\lambda^{3}}(\lambda - 2\bar{X} _ {n}) \gt 0$ for all $\lambda \gt 2\bar{X} _ {n}$. Checking $\ell _ {n}''(\widehat{\lambda}) = -n/\bar{X} _ {n}^{2} \lt 0$ alone certifies only a strict local maximum; global maximization on $(0, \infty)$ follows because $\frac{d}{d\lambda}\ell _ {n}(\lambda) = \frac{n}{\lambda^{2}}(\bar{X} _ {n} - \lambda)$ is strictly positive on $(0, \bar{X} _ {n})$ and strictly negative on $(\bar{X} _ {n}, \infty)$.

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 126-138; manuscript p. 195.

---

### Example (10.3 Bernoulli likelihood maximization)

**Depends on:** Example (10.3 Bernoulli log likelihood), Theorem 10.1

**Statement.**
**Example**: $\pi(x \mid p)=p^{x}(1-p)^{1-x}$. The first order condition is

$$
    0=\frac{d}{d p} \ell _ {n}(p)=\frac{n \bar{X} _ {n}}{p}-\frac{n\left(1-\bar{X} _ {n}\right)}{1-p} .
$$

The unique solution is $\widehat{p}=\bar{X} _ {n}$. The second order condition is

$$
    \frac{d^{2}}{d p^{2}} \ell _ {n}(\widehat{p})=-\frac{n \bar{X} _ {n}}{\widehat{p}^{2}}-\frac{n\left(1-\bar{X} _ {n}\right)}{(1-\widehat{p})^{2}}=-\frac{n}{\widehat{p}(1-\widehat{p})}\lt0 .
$$

Thus $\widehat{p}$ is the maximizer.

**Note (addendum).** Mathematical completion: The displayed first- and second-order conditions require an interior sample mean $\bar{X} _ {n} \in (0, 1)$, on which $\frac{d^{2}}{dp^{2}}\ell _ {n}(p) = -\frac{n\bar{X} _ {n}}{p^{2}} - \frac{n(1-\bar{X} _ {n})}{(1-p)^{2}} \lt 0$ for all $p \in (0, 1)$ gives strict global concavity and $\lim _ {p \downarrow 0}\ell _ {n}(p) = \lim _ {p \uparrow 1}\ell _ {n}(p) = -\infty$. However, for any $p _ {0} \in (0, 1)$ and finite $n \ge 1$, the boundary realizations $\bar{X} _ {n} = 0$ and $\bar{X} _ {n} = 1$ occur with strictly positive probability $(1 - p _ {0})^{n} + p _ {0}^{n} \gt 0$: on $\lbrace\bar{X} _ {n} \in \lbrace0, 1\rbrace\rbrace$ the displayed second derivative $-\frac{n}{\widehat{p}(1-\widehat{p})}$ divides by zero, $L _ {n}(p)$ has no maximizer on the open interval $\Theta = (0, 1)$ (an instance of complete separation, cf. `hansen_2022_econometrics :: Result (25.5 global concavity of probit and logit log-likelihoods)`), and $\widehat{p} = \bar{X} _ {n} \in \lbrace0, 1\rbrace$ is the unique boundary maximizer of $L _ {n}(p) = p^{n\bar{X} _ {n}}(1-p)^{n(1-\bar{X} _ {n})}$ only when the parameter space is closed to $\Theta = [0, 1]$ (with $0^{0} := 1$).

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 140-152; manuscript p. 195-196.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (10.4 exponential population maximum)

**Depends on:** Definition (10.4 expected log density)

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. The log density is $\log f(x \mid \lambda)=-\log \lambda-x / \lambda$ which has expected value

$$
    \ell(\lambda)=𝔼[\log f(X \mid \lambda)]=𝔼[-\log \lambda-X / \lambda]=-\log \lambda-\frac{𝔼[X]}{\lambda}=-\log \lambda-\frac{\lambda _ {0}}{\lambda} .
$$

The first order condition for maximization is $-\lambda^{-1}+\lambda _ {0} \lambda^{-2}=0$ which has the unique solution $\lambda=\lambda _ {0}$. The second order condition is negative so this is a maximum. This shows that the true parameter $\lambda _ {0}$ is the maximizer of $𝔼[\log f(X \mid \lambda)]$.

**Note (addendum).** Mathematical completion: Assumes $\lambda \in \Theta = (0, \infty)$ and $\lambda _ {0} \gt 0$. Because $\ell''(\lambda) = \lambda^{-3}(\lambda - 2\lambda _ {0})$ becomes strictly positive for $\lambda \gt 2\lambda _ {0}$, $\ell$ is not globally concave on $(0, \infty)$; global maximization at $\lambda _ {0}$ follows from $\ell'(\lambda) = \lambda^{-2}(\lambda _ {0} - \lambda)$ being strictly positive on $(0, \lambda _ {0})$ and strictly negative on $(\lambda _ {0}, \infty)$, which in fact holds under *any* true distribution on $[0, \infty)$ with finite positive mean $\lambda _ {0} = 𝔼[X] \gt 0$ (Gourieroux, Monfort, and Trognon (1984, Property 4)).

**Note.** Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 184-190; manuscript p. 196.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471)

---

### Example (10.4 Bernoulli population maximum)

**Depends on:** Definition (10.4 expected log density)

**Statement.**
**Example**: $\pi(x \mid p)=p^{x}(1-p)^{1-x}$. The log density is $\log \pi(x \mid p)=x \log p+(1-x) \log (1-p)$ which has expected value

$$
    \ell(p)=𝔼[\log \pi(X \mid p)]=𝔼[X \log p+(1-X) \log (1-p)]=p _ {0} \log p+\left(1-p _ {0}\right) \log (1-p) .
$$

The first order condition for maximization is

$$
    \frac{p _ {0}}{p}-\frac{1-p _ {0}}{1-p}=0
$$

which has the unique solution $p=p _ {0}$. The second order condition is negative. Hence the true parameter $p _ {0}$ is the maximizer of $𝔼[\log \pi(X \mid p)]$.

**Note (addendum).** Mathematical completion: Solving the interior first-order condition requires $p _ {0} \in (0, 1)$, in which case $\ell''(p) = -p _ {0}/p^{2} - (1-p _ {0})/(1-p)^{2} \lt 0$ for all $p \in (0, 1)$ gives strict global concavity on $(0, 1)$ while $\ell(0) = \ell(1) = -\infty \lt \ell(p _ {0})$ rules out the endpoints of $[0, 1]$. In the degenerate boundary cases $p _ {0} = 0$ or $p _ {0} = 1$ on $\Theta = [0, 1]$ (with $0\log 0 := 0$), $\ell(p) = \log(1-p)$ or $\ell(p) = \log p$ is still uniquely maximized at $p = p _ {0}$, but by strict monotonicity at the boundary rather than a zero-derivative condition.

**Note.** Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 192-204; manuscript p. 196.

---

### Example (10.4 normal population maximum)

**Depends on:** Definition (10.4 expected log density)

**Statement.**
**Example**: Normal distribution with known variance. The density of $X$ is

$$
    f(x \mid \mu)=\frac{1}{\left(2 \pi \sigma _ {0}^{2}\right)^{1 / 2}} \exp \left(-\frac{(x-\mu)^{2}}{2 \sigma _ {0}^{2}}\right) .
$$

The log density is

$$
    \log f(x \mid \mu)=-\frac{1}{2} \log \left(2 \pi \sigma _ {0}^{2}\right)-\frac{(x-\mu)^{2}}{2 \sigma _ {0}^{2}} .
$$

Thus

$$
    \ell(\mu)=-\frac{1}{2} \log \left(2 \pi \sigma _ {0}^{2}\right)-\frac{𝔼\left[(X-\mu)^{2}\right]}{2 \sigma _ {0}^{2}}=-\frac{1}{2} \log \left(2 \pi \sigma _ {0}^{2}\right)-\frac{\left(\mu _ {0}-\mu\right)^{2}}{2 \sigma _ {0}^{2}}-\frac{1}{2 \sigma _ {0}^{2}} .
$$

As this is a quadratic in $\mu$ we can see by inspection that it is maximized at $\mu=\mu _ {0}$.

**Note (printed slip).** In the display for ℓ(μ), the final term is printed as −1/(2σ₀²); since E[(X − μ)²] = (μ₀ − μ)² + σ₀², read −1/2.

**Note (addendum).** Mathematical completion: Assumes $\sigma _ {0}^{2} \gt 0$ and uses the orthogonal second-moment decomposition $𝔼[(X - \mu)^{2}] = 𝔼[((X - \mu _ {0}) + (\mu _ {0} - \mu))^{2}] = \mathop{\mathrm{var}}\nolimits[X] + (\mu _ {0} - \mu)^{2} = \sigma _ {0}^{2} + (\mu _ {0} - \mu)^{2}$ (`Theorem 2.5`). Since $-(\mu - \mu _ {0})^{2}/(2\sigma _ {0}^{2}) \le 0$ with equality if and only if $\mu = \mu _ {0}$, $\mu _ {0} = 𝔼[X]$ uniquely maximizes $\ell(\mu)$ over $ℝ$ for *every* distribution with finite variance $\sigma _ {0}^{2} \lt \infty$, whether normal or not (Gourieroux, Monfort, and Trognon (1984, Theorem 1)).

**Note.** Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 206-224; manuscript p. 197.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471)

---

### Example (10.5 exponential rate transformation)

**Depends on:** Example (10.3 exponential likelihood maximization), Theorem 10.3

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. We know the MLE is $\widehat{\lambda}=\bar{X} _ {n}$. Set $\beta=1 / \lambda$ so $h(\lambda)=1 / \lambda$. The log density of the reparameterized model is $\log f(x \mid \beta)=\log \beta-x \beta$. The log-likelihood function is

$$
    \ell _ {n}(\beta)=n \log \beta-\beta n \bar{X} _ {n}
$$

which has maximizer $\widehat{\beta}=1 / \bar{X} _ {n}=h\left(\bar{X} _ {n}\right)$ as claimed.

**Note (addendum).** Mathematical completion: Assumes $\bar{X} _ {n} \gt 0$ (which holds with probability ${1}$), with $h : (0, \infty) \to (0, \infty)$, $h(\lambda) = 1/\lambda$, a smooth bijection. Unlike the scale log-likelihood $\ell _ {n}(\lambda)$ (`Example (10.3 exponential likelihood curvature)`), the canonical exponential-family rate log-likelihood $\ell _ {n}^{\ast}(\beta) = n\log\beta - n\bar{X} _ {n}\beta$ is strictly globally concave on $(0, \infty)$ since $\frac{d^{2}}{d\beta^{2}}\ell _ {n}^{\ast}(\beta) = -n/\beta^{2} \lt 0$ for all ${\beta \gt 0}$, so the unique critical point $\widehat{\beta} = 1/\bar{X} _ {n}$ is immediately certified as the unique global maximizer (just as Olsen's reparameterization $(\alpha, h) = (\beta/\sigma, 1/\sigma)$ globally concavifies the Tobit log-likelihood in `hansen_2022_econometrics :: Result (27.5 Olsen global concavity of reparameterized Tobit log-likelihood)`).

**Note.** Section 10.5 Invariance Property. Source passage: Ch_10/Ch_10.md, lines 234-240; manuscript p. 197.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (10.6 normal mean)

**Depends on:** Procedure (10.6 maximum likelihood estimation)

**Statement.**
**Example**: Normal distribution with known variance. The density of $X$ is

$$
    f(x \mid \mu)=\frac{1}{\left(2 \pi \sigma _ {0}^{2}\right)^{1 / 2}} \exp \left(-\frac{(x-\mu)^{2}}{2 \sigma _ {0}^{2}}\right) .
$$

The log density is

$$
    \log f(x \mid \mu)=-\frac{1}{2} \log \left(2 \pi \sigma _ {0}^{2}\right)-\frac{(x-\mu)^{2}}{2 \sigma _ {0}^{2}} .
$$

The log likelihood is

$$
    \ell _ {n}(\mu)=-\frac{n}{2} \log \left(2 \pi \sigma _ {0}^{2}\right)-\frac{1}{2 \sigma _ {0}^{2}} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2} .
$$

The F.O.C. for $\widehat{\mu}$ is

$$
    \frac{\partial}{\partial \mu} \ell _ {n}(\widehat{\mu})=\frac{1}{\sigma _ {0}^{2}} \sum _ {i=1}^{n}\left(X _ {i}-\widehat{\mu}\right)=0 .
$$

The solution is

$$
    \widehat{\mu}=\bar{X} _ {n} .
$$

The S.O.C. is

$$
    \frac{\partial^{2}}{\partial \mu^{2}} \ell _ {n}(\widehat{\mu})=-\frac{n}{\sigma _ {0}^{2}}\lt0
$$

as required. The log-likelihood is displayed in Figure 10.2 for $\bar{X} _ {n}=1$. The maximizer is marked as the MLE.

**Note (addendum).** Mathematical completion: Assumes $n \ge 1$ and known $\sigma _ {0}^{2} \gt 0$. Because $\frac{d^{2}}{d\mu^{2}}\ell _ {n}(\mu) = -n/\sigma _ {0}^{2} \lt 0$ is constant and strictly negative on $\Theta = ℝ$ (equivalently, completing the square gives $\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} = \sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} + n(\bar{X} _ {n} - \mu)^{2}$), $\ell _ {n}$ is strictly globally concave and coercive ($\lim _ {\vert\mu\vert\to\infty}\ell _ {n}(\mu) = -\infty$), so $\widehat{\mu} = \bar{X} _ {n}$ is the unique global maximizer for every sample realization; compare `hansen_2022_econometrics :: Result (5.5 normal regression maximum likelihood estimates)`.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 255-291; manuscript p. 198.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (10.6 normal variance)

**Depends on:** Procedure (10.6 maximum likelihood estimation)

**Statement.**
**Example:** Normal distribution with known mean. The density of $X$ is

$$
    f\left(x \mid \sigma^{2}\right)=\frac{1}{\left(2 \pi \sigma^{2}\right)^{1 / 2}} \exp \left(-\frac{\left(x-\mu _ {0}\right)^{2}}{2 \sigma^{2}}\right) .
$$

The log density is

$$
    \log f\left(x \mid \sigma^{2}\right)=-\frac{1}{2} \log (2 \pi)-\frac{1}{2} \log \left(\sigma^{2}\right)-\frac{\left(x-\mu _ {0}\right)^{2}}{2 \sigma^{2}} .
$$

The log likelihood is

$$
    \ell _ {n}\left(\sigma^{2}\right)=-\frac{n}{2} \log (2 \pi)-\frac{n}{2} \log \left(\sigma^{2}\right)-\frac{\sum _ {i=1}^{n}\left(X _ {i}-\mu _ {0}\right)^{2}}{2 \sigma^{2}} .
$$

The F.O.C. for $\widehat{\sigma}^{2}$ is

$$
    0=-\frac{n}{2 \widehat{\sigma}^{2}}+\frac{\sum _ {i=1}^{n}\left(X _ {i}-\mu _ {0}\right)^{2}}{2 \widehat{\sigma}^{4}} .
$$

The solution is

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu _ {0}\right)^{2} .
$$

The S.O.C. is

$$
    \frac{\partial^{2}}{\partial\left(\sigma^{2}\right)^{2}} \ell _ {n}\left(\widehat{\sigma}^{2}\right)=\frac{n}{2 \widehat{\sigma}^{4}}-\frac{\sum _ {i=1}^{n}\left(X _ {i}-\mu _ {0}\right)^{2}}{\widehat{\sigma}^{6}}=-\frac{n}{2 \widehat{\sigma}^{4}}\lt0
$$

as required. The log-likelihood is displayed in Figure 10.3 for $\widehat{\sigma}^{2}=1$. The maximizer is marked as the MLE.

**Note (addendum).** Mathematical completion: Existence of a maximizer on $\Theta = (0, \infty)$ requires $\sum _ {i=1}^{n}(X _ {i} - \mu _ {0})^{2} \gt 0$, which holds with probability ${1}$ under any continuous distribution for all $n \ge 1$ (if $X _ {1} = \dots = X _ {n} = \mu _ {0}$, $\ell _ {n}(\sigma^{2}) = -\frac{n}{2}\log(2\pi\sigma^{2}) \to +\infty$ as $\sigma^{2} \downarrow 0$). Because $\frac{\partial^{2}}{\partial(\sigma^{2})^{2}}\ell _ {n}(\sigma^{2}) = \frac{n}{2\sigma^{6}}(\sigma^{2} - 2\widehat{\sigma}^{2}) \gt 0$ for $\sigma^{2} \gt 2\widehat{\sigma}^{2}$, $\ell _ {n}(\sigma^{2})$ is not globally concave in $\sigma^{2}$ on $(0, \infty)$ (though reparameterizing by the precision $\tau = 1/\sigma^{2} \gt 0$ makes $\ell _ {n}^{\ast}(\tau) = \frac{n}{2}\log(\frac{\tau}{2\pi}) - \frac{n\widehat{\sigma}^{2}}{2}\tau$ strictly globally concave via `Theorem 10.3`); directly in $\sigma^{2}$, global maximization at $\widehat{\sigma}^{2}$ follows from $\frac{\partial}{\partial(\sigma^{2})}\ell _ {n}(\sigma^{2}) = \frac{n}{2\sigma^{4}}(\widehat{\sigma}^{2} - \sigma^{2})$ being ${\gt 0}$ on $(0, \widehat{\sigma}^{2})$ and ${\lt 0}$ on $(\widehat{\sigma}^{2}, \infty)$.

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
    \log f(x \mid \theta)=\left\lbrace\begin{array}{cc}
    -\log (\theta) & 0 \leq x \leq \theta \cr
    -\infty & \text { otherwise } .
    \end{array}\right.
$$

Let $M _ {n}=\max _ {i \leq n} X _ {i}$. The log likelihood is

$$
    \ell _ {n}(\theta)=\left\lbrace\begin{array}{cc}
    -n \log (\theta) & M _ {n} \leq \theta \cr
    -\infty & \text { otherwise } .
    \end{array}\right.
$$

This is an unusually shaped log likelihood. It is negative infinity for $\theta\lt M _ {n}$ and finite for $\theta \geq M _ {n}$. It takes its maximum at $\theta=M _ {n}$ and is negatively sloped for $\theta\gt M _ {n}$. Thus the log-likelihood is maximized at $M _ {n}$. This means

$$
    \widehat{\theta}=\max _ {i \leq n} X _ {i} .
$$

Perhaps this is not surprising. By setting $\widehat{\theta}=\max _ {i \leq n} X _ {i}$ the density $U[0, \widehat{\theta}]$ is consistent with the observed data. Among all densities consistent with the observed data this density has the highest density. This achieves the highest likelihood and so is the MLE.

An interesting and different feature of this likelihood is that the likelihood is not differentiable at the maximum. Thus the MLE does not satisfy a first order condition. Hence the MLE cannot be found by solving first order conditions.

The log-likelihood is displayed in Figure 10.4 for $M _ {n}=0.9$. The maximum is marked as the MLE. The sample points are indicated by the X marks.

**Note (addendum).** Mathematical completion: With parameter space $\Theta = (0, \infty)$, existence of $\widehat{\theta} = M _ {n} \in (0, \infty)$ requires $X _ {i} \ge 0$ for all $i \le n$ and $M _ {n} \gt 0$, both holding with probability ${1}$ under $\mathrm{Uniform}[0, \theta _ {0}]$ ($\theta _ {0} \gt 0$), and strict decrease of $\theta \mapsto -n\log\theta$ on $[M _ {n}, \infty)$ (with $\ell _ {n}(\theta) = -\infty$ on $(0, M _ {n}){}$) certifies $M _ {n}$ as the unique global maximizer. Because the support $[0, \theta]$ moves with $\theta$ (van der Vaart (1998, Example 5.37), van der Vaart (1998, Counterexample 7.9)), this non-regular MLE converges at rate $n$ rather than $\sqrt{n}$ to a non-normal limit: since $ℙ _ {\theta _ {0}}(M _ {n} \le t) = (t/\theta _ {0})^{n}$ on $[0, \theta _ {0}]$, $𝔼 _ {\theta _ {0}}[M _ {n}] = \frac{n}{n+1}\theta _ {0}$, $\mathop{\mathrm{mse}}\nolimits[M _ {n}] = \frac{2\theta _ {0}^{2}}{(n+1)(n+2)} = O(n^{-2})$, the bias-corrected unbiased estimator $\widetilde{\theta} = \frac{n+1}{n}M _ {n}$ has $\mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[\widetilde{\theta}] = \frac{\theta _ {0}^{2}}{n(n+2)} = O(n^{-2})$ (strictly beating the formal $O(n^{-1})$ inverse-score-moment quantity $\theta _ {0}^{2}/n$), and $ℙ _ {\theta _ {0}}(n(\theta _ {0} - M _ {n}) \gt u) = (1 - \frac{u}{n\theta _ {0}})^{n} \to e^{-u/\theta _ {0}}$ ($u \ge 0$) gives $n(\theta _ {0} - \widehat{\theta}) \xrightarrow{d} \mathrm{Exponential}(\theta _ {0})$.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 334-364, 369-371; manuscript p. 199-200.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (10.6 mixture probability)

**Depends on:** Procedure (10.6 maximum likelihood estimation)

**Statement.**
**Example**: Mixture. Suppose that $X \sim f _ {1}(x)$ with probability $p$ and $X \sim f _ {2}(X)$ with probability ${1}-p$ where the densities $f _ {1}$ and $f _ {2}$ are known. The density of $X$ is

$$
    f(x \mid p)=f _ {1}(x) p+f _ {2}(x)(1-p) .
$$

The log-likelihood function is

$$
    \ell _ {n}(p)=\sum _ {i=1}^{n} \log \left(f _ {1}\left(X _ {i}\right) p+f _ {2}\left(X _ {i}\right)(1-p)\right) .
$$

The F.O.C. for $\widehat{p}$ is

$$
    0=\sum _ {i=1}^{n} \frac{f _ {1}\left(X _ {i}\right)-f _ {2}\left(X _ {i}\right)}{f _ {1}\left(X _ {i}\right) \widehat{p}+f _ {2}\left(X _ {i}\right)(1-\widehat{p})} .
$$

This does not have an algebraic solution. Instead, $\widehat{p}$ must be found numerically.

The log-likelihood is displayed in Figure 10.5 for $f _ {1}(x)=\phi(x-1)$ and $f _ {2}(x)=\phi(x+1)$ and given three data points $\lbrace-1, 0.5, 1.5\rbrace$. The maximizer $\widehat{p}=0.69$ is marked as the MLE.

**Note (printed slip).** In the opening sentence, 'X ~ f₂(X)' prints uppercase X as the density argument; read f₂(x).

**Note (addendum).** Mathematical completion: Assume $f _ {1}(X _ {i}) + f _ {2}(X _ {i}) \gt 0$ for all $i = 1, \dots, n$ and parameter space $\Theta = [0, 1]$ (with $f _ {1}(X _ {i}) \ne f _ {2}(X _ {i})$ for at least one $i$ so $\ell _ {n}$ is non-constant). Since $\ell _ {n}''(p) = -\sum _ {i=1}^{n}\frac{(f _ {1}(X _ {i}) - f _ {2}(X _ {i}))^{2}}{(f _ {1}(X _ {i})p + f _ {2}(X _ {i})(1-p))^{2}} \lt 0$ on $(0, 1)$, $\ell _ {n}$ is strictly globally concave on $[0, 1]$. However, because $[0, 1]$ has boundaries at ${0}$ and ${1}$, an interior root $\widehat{p} \in (0, 1)$ of $\ell _ {n}'(\widehat{p}) = 0$ exists if and only if the one-sided boundary derivatives satisfy $\ell _ {n}'(0+) = \sum _ {i=1}^{n}\frac{f _ {1}(X _ {i}) - f _ {2}(X _ {i})}{f _ {2}(X _ {i})} \gt 0$ and $\ell _ {n}'(1-) = \sum _ {i=1}^{n}\frac{f _ {1}(X _ {i}) - f _ {2}(X _ {i})}{f _ {1}(X _ {i})} \lt 0$ (for the plotted data $\lbrace-1, 0.5, 1.5\rbrace$ with $f _ {1}(x) = \phi(x-1)$ and $f _ {2}(x) = \phi(x+1)$, $\ell _ {n}'(0+) \approx 19.94 \gt 0 \gt \ell _ {n}'(1-) \approx -4.81$, yielding unique interior maximizer $\widehat{p} \approx 0.6885$); if $\ell _ {n}'(0+) \le 0$ then $\widehat{p} = 0$, and if $\ell _ {n}'(1-) \ge 0$ then $\widehat{p} = 1$.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 373-393; manuscript p. 200.

---

### Example (10.6 double exponential location)

**Depends on:** Definition 10.5, Definition 10.4

**Statement.**
**Example**: Double Exponential. The density is $f(x \mid \theta) \sim 2^{-1} \exp (-\vert x-\theta\vert)$. The log density is $\log f(x \mid \theta)=$ $-\log (2)-\vert x-\theta\vert$. The log-likelihood is

$$
    \ell _ {n}(\theta)=-n \log (2)-\sum _ {i=1}^{n}\left\vert X _ {i}-\theta\right\vert .
$$

This function is continuous and piecewise linear in $\theta$, with kinks at the $n$ sample points (when the $X _ {i}$ have no ties). The derivative of $\ell _ {n}(\theta)$ for $\theta$ not at a kink point is

$$
    \frac{d}{d \theta} \ell _ {n}(\theta)=\sum _ {i=1}^{n} \mathop{\mathrm{sgn}}\nolimits\left(X _ {i}-\theta\right)
$$

where $\mathop{\mathrm{sgn}}\nolimits(x)=\mathbb{1}\lbrace x\gt0\rbrace-\mathbb{1}\lbrace x\lt0\rbrace$ is "the sign of $x$ ". $\frac{d}{d \theta} \ell _ {n}(\theta)$ is a decreasing step function with steps of size -2 at each of the the $n$ sample points. $\frac{d}{d \theta} \ell _ {n}(\theta)$ equals $n$ for $\theta\gt\max _ {i} X _ {i}$ and equals $-n$ for $\theta\lt\min X _ {i}$. The F.O.C. for $\widehat{\theta}$ is

$$
    \frac{d}{d \theta} \ell _ {n}(\widehat{\theta})=\sum _ {i=1}^{n} \mathop{\mathrm{sgn}}\nolimits\left(X _ {i}-\widehat{\theta}\right)=0
$$

To find the solution we separately consider the cases of odd and even $n$. If $n$ is odd, $\frac{d}{d \theta} \ell _ {n}(\theta)$ crosses 0 at the $(n+1) / 2$ ordered observation (the $(n+1) / 2$ order statistic) which correspond to the sample mean. Thus the MLE is the sample median. If $n$ is even, $\frac{d}{d \theta} \ell _ {n}(\theta)$ equals 0 on the interval between the $n / 2$ and $n / 2+1$ ordered observations. The F.O.C. holds for all $\theta$ on this interval. Thus any value in this interval is a valid MLE. It is typical to define the MLE as the mid-point, which also corresponds to the sample median. So for both odd and even $n$ the MLE $\widehat{\theta}$ equals the sample median.

Two examples of the log-likelihood are displayed in Figure 10.6. Panel (a) shows the log-likelihood for a sample with observations ${\lbrace1,2,3,3.5,3.75\rbrace}$ and panel (a) shows the case of observations ${\lbrace1,2,3,3.5,3.75,4\rbrace}$. Panel (a) has an odd number of observations so has a unique MLE $\widehat{\theta}=3$ as marked. Panel (b) has an even number of observations so the maximum is achieved by an interval. The midpoint $\widehat{\theta}=3.25$ is marked. In both cases the log-likelihood is continuous piece-wise linear and concave with kinks at the observations.

**Note (printed slip).** The text prints that (d/dθ)ℓₙ(θ) equals n for θ > max_i X_i and −n for θ < min X_i; from the displayed sum of sgn(X_i − θ), read −n for θ > max_i X_i and n for θ < min X_i.

**Note (printed slip).** The middle order statistic is called the sample mean, then correctly identified as the sample median in the next sentence.

**Note (printed slip).** The second sample is assigned to panel (a), but the six-observation sample is in panel (b).

**Note (addendum).** Mathematical completion: Read $f(x \mid \theta) = 2^{-1}\exp(-\vert x - \theta\vert)$ in the opening sentence. When $n$ is odd, $\ell _ {n}(\theta) = -n\log 2 - \sum _ {i=1}^{n}\vert X _ {i} - \theta\vert$ is not differentiable at the kink $\widehat{\theta} = X _ {((n+1)/2)}$, so the classical derivative $\frac{d}{d\theta}\ell _ {n}(\widehat{\theta})$ does not exist there (van der Vaart (1998, Example 5.4)). A rigorous derivation valid for *any* sample $X _ {(1)} \le \dots \le X _ {(n)}$ (with or without ties) uses the one-sided directional derivatives (concave superdifferential) of $\ell _ {n}$: for all $\theta \in ℝ$, $D _ {-}\ell _ {n}(\theta) := \lim _ {h \downarrow 0} h^{-1}(\ell _ {n}(\theta) - \ell _ {n}(\theta - h)) = \sum _ {i=1}^{n}(\mathbb{1}\lbrace X _ {i} \ge \theta\rbrace - \mathbb{1}\lbrace X _ {i} \lt \theta\rbrace) = n - 2{\char"23}\lbrace i : X _ {i} \lt \theta\rbrace$ and $D _ {+}\ell _ {n}(\theta) := \lim _ {h \downarrow 0} h^{-1}(\ell _ {n}(\theta + h) - \ell _ {n}(\theta)) = \sum _ {i=1}^{n}(\mathbb{1}\lbrace X _ {i} \gt \theta\rbrace - \mathbb{1}\lbrace X _ {i} \le \theta\rbrace) = 2{\char"23}\lbrace i : X _ {i} \gt \theta\rbrace - n$. By concavity, $\widehat{\theta} \in ℝ$ globally maximizes $\ell _ {n}$ iff $D _ {+}\ell _ {n}(\widehat{\theta}) \le 0 \le D _ {-}\ell _ {n}(\widehat{\theta})$, i.e., ${\char"23}\lbrace i : X _ {i} \lt \widehat{\theta}\rbrace \le n/2$ and ${\char"23}\lbrace i : X _ {i} \gt \widehat{\theta}\rbrace \le n/2$, yielding the exact argmax set $\lbrace X _ {((n+1)/2)}\rbrace$ for odd $n$ and $[X _ {(n/2)}, X _ {(n/2+1)}]$ for even $n$; see also van der Vaart (1998, Example 5.11) and `hansen_2022_econometrics :: Theorem 22.6`.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 398-416, 421-421; manuscript p. 201-202.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

[Next part](part_02.md)
