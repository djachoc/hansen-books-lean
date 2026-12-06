[Probability and Statistics: records](../README.md) / [`examples_ch10`](../examples_ch10.md) / part 2 of 2

### Example (10.7 non-regular likelihood models)

**Depends on:** Definition (10.7 regularity and non-regular models)

**Statement.**
For example, a model which fails the support assumption is the uniform distribution $U[0, \theta]$, as the support $[0, \theta]$ depends on $\theta$. A model which fails the boundary condition is the mixture of normals $f\left(x \mid p, \mu _ {1}, \sigma _ {1}^{2}, \mu _ {2}, \sigma _ {2}^{2}\right)=p \phi _ {\sigma _ {1}}\left(x-\mu _ {1}\right)+(1-p) \phi _ {\sigma _ {2}}\left(x-\mu _ {2}\right)$ when $p=0$ or $p=1$.

**Note (addendum).** Mathematical completion: In the uniform model $U[0, \theta]$ ($\theta _ {0} \gt 0$), the moving upper support endpoint violates DQM (van der Vaart (1998, Counterexample 7.9)) and invalidates differentiation under $\int _ {0}^{\theta}$, giving $𝔼 _ {\theta _ {0}}[S] = -1/\theta _ {0} \ne 0$ and a non-normal $O _ {p}(n^{-1})$ MLE (`Example (10.6 uniform upper endpoint)`, van der Vaart (1998, Example 5.37)). In the normal mixture $p\phi _ {\sigma _ {1}}(x - \mu _ {1}) + (1-p)\phi _ {\sigma _ {2}}(x - \mu _ {2})$ at $p _ {0} = 0$ or $p _ {0} = 1$, non-regularity combines two distinct failures: (i) $p _ {0} \in \partial[0, 1]$ lies on the boundary of the parameter space—even when $(\mu _ {1}, \sigma _ {1}^{2}) \ne (\mu _ {2}, \sigma _ {2}^{2})$ are known, projecting the Gaussian score onto the tangent cone $ℝ _ {+}$ at $p _ {0} = 0$ yields the censored half-normal limit $\sqrt{n}(\widehat{p} - 0) \xrightarrow{d} \max(Z, 0)$ with $Z \sim \mathrm{N}(0, ℐ _ {p}^{-1})$ (Chernoff (1954, Theorem 2), van der Vaart (1998, Theorem 7.12), Andrews (1999, Theorem 3))—and (ii) when $(\mu _ {1}, \sigma _ {1}^{2}, \mu _ {2}, \sigma _ {2}^{2})$ are unknown, the absent component's nuisance parameters $(\mu _ {1}, \sigma _ {1}^{2})$ (if $p _ {0} = 0$) or $(\mu _ {2}, \sigma _ {2}^{2})$ (if $p _ {0} = 1$) have identically zero score and are unidentified under the null, rendering the Fisher information matrix singular.

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 479-479; manuscript p. 204.

**Note (references).** (1) Andrews, Donald W. K. (1999): “Estimation when a parameter is on a boundary,” *Econometrica*, 67, 1341-1383. · [DOI 10.1111/1468-0262.00082](https://doi.org/10.1111/1468-0262.00082) (2) Chernoff, Herman (1954): “On the distribution of the likelihood ratio,” *The Annals of Mathematical Statistics*, 25, 573-578. · [DOI 10.1214/aoms/1177728725](https://doi.org/10.1214/aoms/1177728725) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (10.8 exponential information equality)

**Depends on:** Definition (10.7 efficient score), Definition 10.6, Definition 10.7

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. We know that $𝔼[X]=\lambda _ {0}$ and $\mathop{\mathrm{var}}\nolimits[X]=\lambda _ {0}^{2}$. The log density is $\log (x \mid \theta)=$ $-\log (\lambda)-x / \lambda$ with expectation $\ell(\lambda)=-\log (\lambda)-\lambda _ {0} / \lambda$. The derivative and second derivative of the log density are

$$
    \begin{aligned}
    \frac{d}{d \lambda} \log f(x \mid \lambda) & =-\frac{1}{\lambda}+\frac{x}{\lambda^{2}} \cr
    \frac{d^{2}}{d \lambda^{2}} \log f(x \mid \lambda) & =\frac{1}{\lambda^{2}}-2 \frac{x}{\lambda^{3}} .
    \end{aligned}
$$

The efficient score is the first derivative evaluated at $X$ and $\lambda _ {0}$

$$
    S=\frac{d}{d \lambda} \log f\left(X \mid \lambda _ {0}\right)=-\frac{1}{\lambda _ {0}}+\frac{X}{\lambda _ {0}^{2}} .
$$

It has expectation

$$
    𝔼[S]=-\frac{1}{\lambda _ {0}}+\frac{𝔼[S]}{\lambda _ {0}^{2}}=-\frac{1}{\lambda _ {0}}+\frac{\lambda _ {0}}{\lambda _ {0}^{2}}=0
$$

and variance

$$
    \mathop{\mathrm{var}}\nolimits[S]=\mathop{\mathrm{var}}\nolimits\left[-\frac{1}{\lambda _ {0}}+\frac{X}{\lambda _ {0}^{2}}\right]=\frac{1}{\lambda _ {0}^{4}} \mathop{\mathrm{var}}\nolimits[X]=\frac{\lambda _ {0}^{2}}{\lambda _ {0}^{4}}=\frac{1}{\lambda _ {0}^{2}} .
$$

The expected Hessian is

$$
    ℋ _ {\lambda}=-\frac{d^{2}}{d \lambda^{2}} \ell\left(\lambda _ {0}\right)=-\frac{1}{\lambda _ {0}^{2}}+2 \frac{\lambda _ {0}}{\lambda _ {0}^{3}}=\frac{1}{\lambda _ {0}^{2}} .
$$

An alternative calculation is

$$
    ℋ _ {\lambda}=𝔼\left[-\frac{d^{2}}{d \lambda^{2}} \log f\left(X \mid \lambda _ {0}\right)\right]=-\frac{1}{\lambda _ {0}^{2}}+2 \frac{𝔼[X]}{\lambda _ {0}^{3}}=-\frac{1}{\lambda _ {0}^{2}}+2 \frac{\lambda _ {0}}{\lambda _ {0}^{3}}=\frac{1}{\lambda _ {0}^{2}} .
$$

Thus

$$
    ℐ _ {\lambda}=\mathop{\mathrm{var}}\nolimits[S]=\frac{1}{\lambda _ {0}^{2}}=ℋ _ {\lambda}
$$

and the information equality holds.

**Note (printed slip).** The introductory formula prints log(x ∣ θ) for the log density denoted log f(x ∣ λ) in the derivative displays.

**Note (printed slip).** In the display for E[S], the middle expression prints E[S]/λ₀²; read E[X]/λ₀².

**Note.** Section 10.8 Examples. Source passage: Ch_10/Ch_10.md, lines 507-552; manuscript p. 204-205.

---

### Example (10.8 normal variance information)

**Depends on:** Definition (10.7 efficient score), Definition 10.6, Definition 10.7

**Statement.**
**Example**: $X \sim \mathrm{\nobreakspace N}(0, \theta)$. We parameterize the variance as $\theta$ rather than $\sigma^{2}$ so that it is notationally easier to take derivatives. We know $𝔼[X]=0$ and $\mathop{\mathrm{var}}\nolimits[X]=𝔼\left[X^{2}\right]=\theta _ {0}$. The log density is

$$
    \log f(x \mid \theta)=-\frac{1}{2} \log (2 \pi)-\frac{1}{2} \log (\theta)-\frac{x^{2}}{2 \theta}
$$

with expectation

$$
    \ell(\theta)=-\frac{1}{2} \log (2 \pi)-\frac{1}{2} \log (\theta)-\frac{\theta _ {0}}{2 \theta},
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
    S=\frac{d}{d \theta} \log f\left(X \mid \theta _ {0}\right)=\frac{X^{2}-\theta _ {0}}{2 \theta _ {0}^{2}} .
$$

It has mean

$$
    𝔼[S]=𝔼\left[\frac{X^{2}-\theta _ {0}}{2 \theta _ {0}^{2}}\right]=0
$$

and variance

$$
    \mathop{\mathrm{var}}\nolimits[S]=\frac{𝔼\left[\left(X^{2}-\theta _ {0}\right)^{2}\right]}{4 \theta _ {0}^{4}}=\frac{𝔼\left[X^{4}-2 X^{2} \theta _ {0}+\theta _ {0}^{2}\right]}{4 \theta _ {0}^{4}}=\frac{3 \theta _ {0}^{2}-2 \theta _ {0}^{2}+\theta _ {0}^{2}}{4 \theta _ {0}^{4}}=\frac{1}{2 \theta _ {0}^{2}} .
$$

The expected Hessian is

$$
    ℋ _ {\theta}=-\frac{d^{2}}{d \theta^{2}} \ell\left(\theta _ {0}\right)=-\frac{1}{2 \theta _ {0}^{2}}+\frac{\theta _ {0}}{\theta _ {0}^{3}}=\frac{1}{2 \theta _ {0}^{2}} .
$$

Equivalently it can be found by calculating

$$
    ℋ _ {\theta}=𝔼\left[-\frac{d^{2}}{d \theta^{2}} \log f\left(X \mid \theta _ {0}\right)\right]=𝔼\left[\frac{2 X^{2}-\theta _ {0}}{2 \theta _ {0}^{3}}\right]=\frac{1}{2 \theta _ {0}^{2}} .
$$

Thus

$$
    ℐ _ {\theta}=\mathop{\mathrm{var}}\nolimits[S]=\frac{1}{2 \theta _ {0}^{2}}=ℋ _ {\theta}
$$

and the information equality holds.

**Note.** Section 10.8 Examples. Source passage: Ch_10/Ch_10.md, lines 554-611; manuscript p. 205-206.

---

### Example (10.8 double exponential information)

**Depends on:** Definition (10.7 efficient score), Definition 10.6, Definition 10.7, Theorem A.22

**Statement.**
**Example**: $X \sim 2^{-1} \exp (-\vert x-\theta\vert)$ for $x \in ℝ$. The log density is $\log f(x \mid \theta)=-\log (2)-\vert x-\theta\vert$. The derivative of the log density is

$$
    \frac{d}{d \theta} \log f(x \mid \theta)=\mathop{\mathrm{sgn}}\nolimits(x-\theta) .
$$

The second derivative does not exist at $x=\theta$. The efficient score is the first derivative evaluated at $X$ and $\theta _ {0}$

$$
    S=\frac{d}{d \theta} \log f\left(X \mid \theta _ {0}\right)=\mathop{\mathrm{sgn}}\nolimits\left(X-\theta _ {0}\right) .
$$

Since $X$ is symmetrically distributed about $\theta _ {0}$ and $S^{2}=1$ we deduce that $𝔼[S]=0$ and $𝔼\left[S^{2}\right]=1$. The expected log-density is

$$
    \begin{aligned}
    \ell(\theta) & =-\log (2)-𝔼\vert X-\theta\vert \cr
    & =-\log (2)-\int _ {-\infty}^{\infty}\vert x-\theta\vert f\left(x \mid \theta _ {0}\right) d x \cr
    & =-\log (2)+\int _ {-\infty}^{\theta}(x-\theta) f\left(x \mid \theta _ {0}\right) d x-\int _ {\theta}^{\infty}(x-\theta) f\left(x \mid \theta _ {0}\right) d x .
    \end{aligned}
$$

By the Leibniz Rule (Theorem A.22)

$$
    \begin{aligned}
    \frac{d}{d \theta} \ell(\theta) & =(\theta-\theta) f\left(x \mid \theta _ {0}\right)-\int _ {-\infty}^{\theta} f\left(x \mid \theta _ {0}\right) d x-(\theta-\theta) f\left(x \mid \theta _ {0}\right)+\int _ {\theta}^{\infty} f\left(x \mid \theta _ {0}\right) d x \cr
    & =1-2 F\left(\theta \mid \theta _ {0}\right) .
    \end{aligned}
$$

The expected Hessian is

$$
    ℋ _ {\theta}=-\frac{d^{2}}{d \theta^{2}} \ell\left(\theta _ {0}\right)=-\frac{d}{d \theta}\left(1-2 F\left(\theta \mid \theta _ {0}\right)\right)=2 f\left(x _ {0} \mid \theta _ {0}\right)=1 .
$$

Hence

$$
    ℐ _ {\theta}=\mathop{\mathrm{var}}\nolimits[S]=1=ℋ _ {\theta}
$$

and the information equality holds.

**Note (printed slip).** In the Leibniz-rule display for (d/dθ)ℓ(θ), both boundary terms are printed as (θ − θ)f(x ∣ θ₀); read (θ − θ)f(θ ∣ θ₀).

**Note (printed slip).** In the display for H_θ, 2f(x₀ ∣ θ₀) is printed; read 2f(θ₀ ∣ θ₀).

**Note (addendum).** Mathematical completion: Here $\frac{d}{d\theta}\log f(x \mid \theta) = \mathop{\mathrm{sgn}}\nolimits(x - \theta)$ holds for $x \ne \theta$ (hence $P _ {\theta _ {0}}$-almost surely) and $S^{2} = \mathbb{1}\lbrace X \ne \theta _ {0}\rbrace = 1$ holds $P _ {\theta _ {0}}$-almost surely since $ℙ _ {\theta _ {0}}(X = \theta _ {0}) = 0$. Because Appendix A states `Theorem A.22` on finite intervals $[a(\theta), b(\theta)]$ whereas the split integrals run over $(-\infty, \theta)$ and $(\theta, \infty)$, justify differentiating $\ell(\theta)$ directly via `Theorem A.19` (First Fundamental Theorem of Calculus): since $x \mapsto f(x \mid \theta _ {0})$ and $x \mapsto x f(x \mid \theta _ {0})$ are continuous and integrable on $ℝ$, writing $\int _ {-\infty}^{\theta}(x - \theta)f(x \mid \theta _ {0})\thinspace dx = \int _ {-\infty}^{\theta} x f(x \mid \theta _ {0})\thinspace dx - \theta F(\theta \mid \theta _ {0})$ and differentiating by the product rule gives $\theta f(\theta \mid \theta _ {0}) - F(\theta \mid \theta _ {0}) - \theta f(\theta \mid \theta _ {0}) = -F(\theta \mid \theta _ {0})$, and analogously $-\frac{d}{d\theta}\int _ {\theta}^{\infty}(x - \theta)f(x \mid \theta _ {0})\thinspace dx = 1 - F(\theta \mid \theta _ {0})$, summing to $1 - 2F(\theta \mid \theta _ {0})$. Note that while $ℐ _ {\theta} = ℋ _ {\theta} = -\ell''(\theta _ {0}) = 1$ holds (consistent with DQM regularity in van der Vaart (1998, Example 7.8) and van der Vaart (1998, Theorem 5.39)), the single-observation Hessian formula of `Result (10.7 expected single-observation Hessian)` fails here because $-\frac{d^{2}}{d\theta^{2}}\log f(X \mid \theta _ {0}) = 0$ $P _ {\theta _ {0}}$-a.s. (its distributional derivative is the Dirac mass $2\delta _ {0}(X - \theta _ {0}){}$).

**Note.** Section 10.8 Examples. Source passage: Ch_10/Ch_10.md, lines 613-656; manuscript p. 206.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Example (10.10 exponential scale efficiency)

**Depends on:** Example (10.3 exponential likelihood maximization), Example (10.8 exponential information equality), Definition 10.8, Definition 10.9

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. We have calculated that $ℐ _ {\lambda}=\lambda^{-2}$. Thus the Cramér-Rao lower bound is $\lambda^{2} / n$. We have also found that the MLE for $\theta$ is $\widehat{\theta}=\bar{X} _ {n}$. This is an unbiased estimator and $\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=n^{-1} \mathop{\mathrm{var}}\nolimits[X]=\lambda^{2} / n$ which equals the CRLB. Thus this MLE is Cramér-Rao efficient.

**Note (printed slip).** In 'the MLE for θ is θ̂ = X̄ₙ', read λ and λ̂ for θ and θ̂.

**Note.** Section 10.10 Examples. Source passage: Ch_10/Ch_10.md, lines 676-676; manuscript p. 207.

---

### Example (10.10 normal mean efficiency)

**Depends on:** Example (10.6 normal mean), Theorem 10.5, Definition 10.8, Definition 10.9

**Statement.**
**Example**: $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ with known $\sigma^{2}$. We first calculate the information. The second derivative of the log density is

$$
    \frac{d^{2}}{d \mu^{2}} \log f(x \mid \mu)=\frac{d^{2}}{d \mu^{2}}\left(-\frac{1}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{(x-\mu)^{2}}{2 \sigma^{2}}\right)=-\frac{1}{\sigma^{2}} .
$$

Hence $ℐ _ {\mu}=\sigma^{-2}$. Thus the CRLB is $\sigma^{2} / n$. The MLE is $\widehat{\mu}=\bar{X} _ {n}$ which is unbiased and has variance $\mathop{\mathrm{var}}\nolimits[\widehat{\mu}]=$ $\sigma^{2} / n$ which equals the CRLB. Hence this MLE is Cramér-Rao efficient.

**Note.** Section 10.10 Examples. Source passage: Ch_10/Ch_10.md, lines 678-684; manuscript p. 207.

---

### Example (10.10 joint normal information)

**Depends on:** Theorem 10.5, Definition 10.8, Definition 10.9

**Statement.**
**Example**: $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ with unknown $\mu$ and $\sigma^{2}$. We need to calculate the information matrix for the parameter vector $\theta=\left(\mu, \sigma^{2}\right)$. The log density is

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
    ℐ _ {\theta}=𝔼\left[\begin{array}{cc}
    \frac{1}{\sigma^{2}} & \frac{X-\mu}{2 \sigma^{4}} \cr
    \frac{X-\mu}{2 \sigma^{4}} & \frac{(X-\mu)^{2}}{\sigma^{6}}-\frac{1}{2 \sigma^{4}}
    \end{array}\right]=\left(\begin{array}{cc}
    \frac{1}{\sigma^{2}} & 0 \cr
    0 & \frac{1}{2 \sigma^{4}}
    \end{array}\right) .
$$

The lower bound is

$$
    \mathop{\mathrm{CRLB}}\nolimits=\left(n ℐ _ {\theta}\right)^{-1}=\left(\begin{array}{cc}
    \sigma^{2} / n & 0 \cr
    0 & 2 \sigma^{4} / n
    \end{array}\right) .
$$

Two things are interesting about this result. First, the information matrix is diagonal. This means that the information for $\mu$ and $\sigma^{2}$ are unrelated. Second, the diagonal terms are identical to the CRLB from the simpler cases where $\sigma^{2}$ or $\mu$ is known.

Consider estimation of $\mu$. The CRLB is $\sigma^{2} / n$ which equals the variance of the sample mean. Thus the sample mean is Cramér-Rao efficient.

Now consider estimation of $\sigma^{2}$. The CRLB is $2 \sigma^{4} / n$. The moment estimator $\widehat{\sigma}^{2}$ (which equals the MLE) is biased. The unbiased estimator is $s^{2}=(n-1)^{-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X}\right)^{2}$. In the normal sampling model this has the exact distribution $\sigma^{2} \chi _ {n-1}^{2} /(n-1)$ which has variance

$$
    \mathop{\mathrm{var}}\nolimits\left[s^{2}\right]=\mathop{\mathrm{var}}\nolimits\left[\frac{\sigma^{2} \chi _ {n-1}^{2}}{n-1}\right]=\frac{2 \sigma^{4}}{n-1}\gt\frac{2 \sigma^{4}}{n} .
$$

Thus the unbiased estimator is not Cramér-Rao efficient.

**Note (printed slip).** The second variance derivative is printed with ∂ in the numerator where the order requires ∂².

**Note (printed slip).** The mixed second derivative is printed as −(x − μ)/(2σ⁴); differentiating (x − μ)/σ² with respect to σ² gives −(x − μ)/σ⁴.

**Note (printed slip).** In the matrix for I_θ, both off-diagonal entries inside E[·] are printed as (X − μ)/(2σ⁴); read (X − μ)/σ⁴ (their expectation remains 0).

**Note (addendum).** Mathematical completion: Assumes $\sigma^{2} \gt 0$ and $n \ge 2$ (for $s^{2} = (n-1)^{-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2}$ to be defined without division by zero, using $(n-1)s^{2}/\sigma^{2} \sim \chi _ {n-1}^{2}$ from `Theorem 6.6` and $\mathop{\mathrm{var}}\nolimits[\chi _ {n-1}^{2}] = 2(n-1){}$); compare Bickel, Klaassen, Ritov, and Wellner (1993, Example 2.4.1) and `hansen_2022_econometrics :: Result (5.14 normal regression information matrix)`. Moreover, not only does $s^{2}$ fail to attain $2\sigma^{4}/n$, *no* unbiased estimator $\widetilde{\sigma}^{2}$ of $\sigma^{2}$ can attain $2\sigma^{4}/n$ when $\mu$ is unknown (nor in linear regression, cf. `hansen_2022_econometrics :: Result (5.14 inefficiency of the unbiased variance estimator)`): by `Definition 10.9` and `Theorem 10.6`, attaining $\mathop{\mathrm{var}}\nolimits[\widetilde{\sigma}^{2}] = 2\sigma^{4}/n$ would require $\widetilde{\sigma}^{2} - \sigma^{2} = (n/(2\sigma^{4}))^{-1}[S _ {n}(\mu, \sigma^{2})] _ {2} = n^{-1}\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} - \sigma^{2}$ almost surely, which depends on the unknown nuisance parameter $\mu$ and therefore cannot equal any $\mu$-free statistic ($s^{2}$ is in fact the unique minimum-variance unbiased estimator of $\sigma^{2}$ by the Lehmann–Scheffé theorem, whereas the biased MLE $\widehat{\sigma}^{2} = \frac{n-1}{n}s^{2}$ has strictly smaller MSE $\frac{2n-1}{n^{2}}\sigma^{4} \lt \frac{2}{n-1}\sigma^{4}$ for all $n \ge 2$).

**Note.** Section 6.20 gives the distribution of the sample variance under normal sampling. Section 10.10 Examples. Source passage: Ch_10/Ch_10.md, lines 686-742; manuscript p. 207-208.

**Note (references).** (1) Bickel, Peter J., Chris A. J. Klaassen, Ya'acov Ritov, and Jon A. Wellner (1993): *Efficient and Adaptive Estimation for Semiparametric Models*, Johns Hopkins University Press; reprinted 1998, Springer. · [ISBN 0-8018-4541-6](https://openlibrary.org/isbn/0801845416) · [ISBN 0-387-98473-9 (1998 reprint)](https://openlibrary.org/isbn/0387984739) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (10.15 exponential standard errors)

**Depends on:** Example (10.3 exponential likelihood maximization), Example (10.8 exponential information equality), Definition (10.15 expected Hessian estimator), Definition (10.15 sample Hessian estimator), Definition (10.15 outer product estimator), Definition (10.15 asymptotic standard errors)

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. Recall that $\widehat{\lambda}=\bar{X} _ {n}$, the first and second derivatives of the log density are $\frac{d}{d \lambda} \log f(x \mid \lambda)=-1 / \lambda+x / \lambda^{2}$ and $\frac{d^{2}}{d \lambda^{2}} \log f(x \mid \lambda)=1 / \lambda^{2}-2 x / \lambda^{3}$. We find

$$
    \begin{aligned}
    \widehat{ℋ}(\lambda) & =\frac{1}{n} \sum _ {i=1}^{n}-\frac{\partial^{2}}{\partial \lambda^{2}} \log f\left(X _ {i} \mid \lambda\right)=\frac{1}{n} \sum _ {i=1}^{n}\left(-\frac{1}{\lambda^{2}}+\frac{2 X _ {i}}{\lambda^{3}}\right)=-\frac{1}{\lambda^{2}}+\frac{2 \bar{X} _ {n}}{\lambda^{3}} \cr
    \widehat{ℋ} & =-\frac{1}{\bar{X} _ {n}^{2}}+\frac{2 \bar{X} _ {n}}{\bar{X} _ {n}^{3}}=\frac{1}{\bar{X} _ {n}^{2}} .
    \end{aligned}
$$

Hence

$$
    \widehat{V} _ {0}=\widehat{V} _ {1}=\bar{X} _ {n}^{2} .
$$

Also

$$
    \begin{aligned}
    \widehat{ℐ}(\lambda) & =\frac{1}{n} \sum _ {i=1}^{n}\left(\frac{\partial}{\partial \lambda} \log f\left(X _ {i} \mid \lambda\right)\right)^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(\frac{X _ {i}-\lambda}{\lambda^{2}}\right)^{2} \cr
    \widehat{ℐ} & =\widehat{ℐ}(\widehat{\lambda})=\frac{1}{n} \sum _ {i=1}^{n}\left(\frac{X _ {i}-\bar{X}}{\bar{X} _ {n}^{2}}\right)^{2}=\frac{\widehat{\sigma}^{2}}{\bar{X}^{4}} .
    \end{aligned}
$$

Hence

$$
    \widehat{V} _ {2}=\frac{\bar{X}^{4}}{\widehat{\sigma}^{2}} .
$$

A standard error for $\widehat{\lambda}$ is $s(\widehat{\theta})=n^{-1 / 2} \bar{X} _ {n}$ if $\widehat{V} _ {0}$ or $\widehat{V} _ {1}$ is used, or $s(\widehat{\theta})=n^{-1 / 2} \bar{X} _ {n}^{2} / \widehat{\sigma}$ if $s(\widehat{\theta})=n^{-1 / 2} \bar{X} _ {n}$ if $\widehat{V} _ {2}$ is used.

**Note (printed slip).** In the final sentence, s(θ̂) is printed for the standard error of λ̂; read s(λ̂).

**Note (printed slip).** In the final sentence, 'if s(θ̂) = n⁻¹ᐟ² X̄ₙ if V̂₂ is used' repeats the first formula by mistake; read simply 'if V̂₂ is used'.

**Note (addendum).** Mathematical completion: Finite-sample well-definedness requires $\bar{X} _ {n} \gt 0$ (which holds with probability ${1}$ for all $n \ge 1$) for $\widehat{V} _ {0}, \widehat{V} _ {1}$ and additionally $\widehat{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} \gt 0$ for $\widehat{V} _ {2} = \bar{X} _ {n}^{4}/\widehat{\sigma}^{2}$ (which fails identically when $n = 1$, where $\widehat{\sigma}^{2} = 0$, in agreement with the general rank bound $n \ge m + 1 = 2$ of `Definition (10.15 outer product estimator)`, and holds with probability ${1}$ for all $n \ge 2$ under continuous exponential sampling; also note $\bar{X}$ and $\bar{X} _ {n}$ denote the same sample mean).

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

**Note (addendum).** Mathematical completion: Assume $X _ {i} \gt 0$ a.s. For $(\mu, \sigma^{2}) \in ℝ \times (0, \infty)$ and $Y _ {i} := \log X _ {i}$, the log-normal log-density decomposes via the change-of-variables Jacobian $d y/d x = 1/x$ (`Theorem 2.2`) as $\log f(X _ {i} \mid \mu, \sigma^{2}) = -\log X _ {i} - \frac{1}{2}\log(2\pi\sigma^{2}) - \frac{(Y _ {i} - \mu)^{2}}{2\sigma^{2}} = -\log X _ {i} + \log \phi _ {\mu,\sigma^{2}}(Y _ {i})$. Since $-\sum _ {i=1}^{n}\log X _ {i}$ does not depend on $(\mu, \sigma^{2})$, maximizing $\ell _ {n}(\mu, \sigma^{2})$ is algebraically identical to normal MLE on $\lbrace Y _ {1}, \dots, Y _ {n}\rbrace$ (yielding $\widehat{\mu} = \bar{Y} _ {n}$ and $\widehat{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n}(Y _ {i} - \bar{Y} _ {n})^{2}$ whenever the $Y _ {i}$ are not all equal). At the population level, assuming $𝔼[(\log X)^{2}] \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[\log X] \gt 0$, maximizing $\ell(\mu, \sigma^{2}) = -𝔼[\log X] - \frac{1}{2}\log(2\pi\sigma^{2}) - \frac{\mathop{\mathrm{var}}\nolimits[\log X] + (𝔼[\log X] - \mu)^{2}}{2\sigma^{2}}$ (and, when $\int _ {0}^{\infty} f(x)\vert\log f(x)\vert\thinspace dx \lt \infty$, minimizing $\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\mu,\sigma^{2}})$ via `Theorem 10.14`) yields the unique pseudo-true parameters $\mu _ {0} = 𝔼[\log X]$ and $\sigma _ {0}^{2} = \mathop{\mathrm{var}}\nolimits[\log X]$.

**Note.** Section 10.17 Approximating Models. Source passage: Ch_10/Ch_10.md, lines 1045-1045; manuscript p. 215.

---

### Example (10.19 robust exponential variance)

**Depends on:** Example (10.15 exponential standard errors), Definition (10.19 robust covariance and standard errors)

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. We found earlier that the MLE is $\widehat{\lambda}=\bar{X} _ {n}, \widehat{ℋ}=1 / \bar{X} _ {n}^{2}$, and $\widehat{ℐ}=\widehat{\sigma}^{2} / \bar{X}^{4}$. It follows that the robust variance estimator is $\widehat{V}=\widehat{ℋ}^{-2} \widehat{ℐ}=\bar{X} _ {n}^{4} \widehat{\sigma}^{2} / \bar{X}^{4}=\widehat{\sigma}^{2}$.

The lesson is that in the exponential model while the classical Hessian-based estimator for the asymptotic variance is $\bar{X} _ {n}^{2}$, when we allow for potential mis-specification the estimator for the asymptotic variance is $\widehat{\sigma}^{2}$. The Hessian-based estimator exploits the knowledge that the variance of $X$ is $\lambda^{2}$, while the robust estimator does not make this information.

**Note (addendum).** Mathematical completion: Under any data-generating distribution on $[0, \infty)$ with $\lambda _ {0} := 𝔼[X] \gt 0$ and $\sigma^{2} := \mathop{\mathrm{var}}\nolimits[X] \lt \infty$, the exponential QMLE $\widehat{\lambda} = \bar{X} _ {n}$ has pseudo-true parameter $\lambda _ {0}$ (Gourieroux, Monfort, and Trognon (1984, Theorem 1)), $ℋ _ {\lambda} = \lambda _ {0}^{-2}$, $ℐ _ {\lambda} = 𝔼[(X - \lambda _ {0})^{2}/\lambda _ {0}^{4}] = \sigma^{2}/\lambda _ {0}^{4}$, and sandwich asymptotic variance $V = ℋ _ {\lambda}^{-2}ℐ _ {\lambda} = \sigma^{2}$, matching the direct CLT $\sqrt{n}(\bar{X} _ {n} - \lambda _ {0}) \xrightarrow{d} \mathrm{N}(0, \sigma^{2})$ (`Theorem 8.4`) and estimated consistently by $\widehat{V} = \widehat{\sigma}^{2}$ (forming the intermediate quantities $\widehat{ℋ}$ and $\widehat{ℐ}$ requires $\bar{X} _ {n} \gt 0$, while $\bar{X}$ and $\bar{X} _ {n}$ denote the same sample mean; in the final sentence, read 'make use of this information').

**Note.** Section 10.19 Variance Estimation under Mis-Specification. Source passage: Ch_10/Ch_10.md, lines 1084-1086; manuscript p. 216.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471)

---

### Example (10.19 robust normal variance)

**Depends on:** Example (10.8 normal variance information), Definition (10.19 robust covariance and standard errors)

**Statement.**
**Example**: $X \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$. We found earlier that the MLE for $\widehat{\sigma}^{2}$ is $\widehat{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n} X _ {i}^{2}, \frac{d}{d \sigma^{2}} \log f\left(x \mid \sigma^{2}\right)=$ $\left(x^{2}-\sigma^{2}\right) / 2 \sigma^{4}$, and $\frac{d^{2}}{d\left(\sigma^{2}\right)^{2}} \log f\left(x \mid \sigma^{2}\right)=\left(\sigma^{2}-2 x^{2}\right) / 2 \sigma^{6}$. Hence

$$
    \widehat{ℋ}=\frac{1}{n} \sum _ {i=1}^{n} \frac{-\widehat{\sigma}^{2}+2 X _ {i}^{2}}{2 \widehat{\sigma}^{6}}=\frac{1}{2 \widehat{\sigma}^{4}}
$$

and

$$
    \widehat{ℐ}=\frac{1}{n} \sum _ {i=1}^{n}\left(\frac{X _ {i}^{2}-\widehat{\sigma}^{2}}{2 \widehat{\sigma}^{4}}\right)^{2}=\frac{\widehat{v}^{2}}{4 \widehat{\sigma}^{8}}
$$

where

$$
    \widehat{v}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}^{2}-\widehat{\sigma}^{2}\right)^{2}=\widehat{\mathop{\mathrm{var}}\nolimits\left[X _ {i}^{2}\right]} .
$$

It follows that the Hessian variance estimator is $\widehat{V} _ {1}=\widehat{ℋ}^{-1}=2 \widehat{\sigma}^{4}$, the outer product estimator is $\widehat{V} _ {2}=$ $\widehat{ℐ}^{-1}=4 \widehat{\sigma}^{8} / \widehat{v}^{2}$, and the robust variance estimator is $\widehat{V}=\widehat{ℋ}^{-2} \widehat{ℐ}=\widehat{v}^{2}$.

The lesson is that the classical Hessian estimator $2 \widehat{\sigma}^{4}$ uses the assumption that $𝔼\left[X^{4}\right]=3 \sigma^{4}$. The robust estimator does not use this assumption and uses the direct estimator of the variance of $X^{2}$.

**Note (printed slip).** In 'the MLE for σ̂² is σ̂² = ...', read 'the MLE for σ² is σ̂² = ...'.

**Note (addendum).** Mathematical completion: Forming $\widehat{ℋ}, \widehat{ℐ}$, and $\widehat{V} _ {1}$ requires $\widehat{\sigma}^{2} \gt 0$, and forming $\widehat{V} _ {2} = 4\widehat{\sigma}^{8}/\widehat{v}^{2}$ additionally requires $\widehat{v}^{2} \gt 0$ (hence $n \ge 2$ with $X _ {i}^{2}$ not all identical), whereas $\widehat{V} = \widehat{v}^{2}$ is well-defined for all $n \ge 1$. Under any true distribution with $\sigma _ {0}^{2} := 𝔼[X^{2}] \gt 0$ and $𝔼[X^{4}] \lt \infty$ (not necessarily zero-mean or normal), $\widehat{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n} X _ {i}^{2}$ has pseudo-true parameter $\sigma _ {0}^{2}$, sandwich asymptotic variance $V = (2\sigma _ {0}^{4})^{2}(\mathop{\mathrm{var}}\nolimits[X^{2}]/(4\sigma _ {0}^{8})) = \mathop{\mathrm{var}}\nolimits[X^{2}]$ (which collapses to $2\sigma _ {0}^{4}$ iff $𝔼[X^{4}] = 3\sigma _ {0}^{4}$, i.e., zero excess fourth-moment kurtosis relative to $\mathrm{N}(0, \sigma _ {0}^{2})$, cf. `hansen_2022_econometrics :: Definition (11.9 Gaussian maximum likelihood estimator)`), and $\widehat{V} = \widehat{v}^{2} \xrightarrow{p} \mathop{\mathrm{var}}\nolimits[X^{2}]$ by `Theorem 7.4` and `Theorem 7.7`.

**Note.** Section 10.19 Variance Estimation under Mis-Specification. Source passage: Ch_10/Ch_10.md, lines 1088-1108; manuscript p. 216-217.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

[Previous part](part_01.md) · End of [`examples_ch10`](../examples_ch10.md)
