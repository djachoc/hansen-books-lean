[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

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
