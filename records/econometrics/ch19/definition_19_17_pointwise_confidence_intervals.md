[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.17 pointwise confidence intervals)

**Depends on:** Definition (19.16 variance estimators and standard errors for kernel regression)

**Statement.**
We can construct asymptotic confidence intervals. An 95\% interval for $m(x)$ is

$$
    \widehat{m}(x) \pm 1.96 \sqrt{\widehat{V} _ {\widehat{m}(x)}} . \qquad (19.20)
$$

This confidence interval can be plotted along with $\widehat{m}(x)$ to assess precision.

It should be noted, however, that this confidence interval has two unusual properties. First, it is pointwise in $x$, meaning that it is designed to have coverage probability at each $x$ not uniformly across $x$. Thus they are typically called **pointwise confidence intervals**.

**Note (addendum).** Mathematical completion: Let $z _ {1-\alpha/2} = \Phi^{-1}(1 - \alpha/2)$ denote the standard normal quantile ($z _ {0.975} \approx 1.95996 \simeq 1.96$ for $1 - \alpha = 0.95$). Under `Theorem 19.9` with $\sigma^{2}(x) \gt 0$, ratio-consistent variance estimation $nh\widehat{V} _ {\widehat{m}(x)} \xrightarrow{p} V(x) := R _ {K}\sigma^{2}(x)/f(x) \gt 0$, and an AIMSE-rate bandwidth $h _ {n} = c n^{-1/5}$ ($c \gt 0$, so $\sqrt{nh _ {n}}\thinspace h _ {n}^{2} = c^{5/2}$), `Theorem 6.7` yields $\frac{\widehat{m}(x) - m(x)}{\sqrt{\widehat{V} _ {\widehat{m}(x)}}} \xrightarrow{d} \mathrm{N}(\mu _ {b}(x), 1)$ with asymptotic bias-to-standard-error shift $\mu _ {b}(x) := c^{5/2}B(x)/\sqrt{V(x)}$. Consequently, the exact limiting pointwise coverage probability of $\widehat{m}(x) \pm z _ {1-\alpha/2}\sqrt{\widehat{V} _ {\widehat{m}(x)}}$ for the true $m(x)$ is $\Phi(z _ {1-\alpha/2} - \mu _ {b}(x)) - \Phi(-z _ {1-\alpha/2} - \mu _ {b}(x))$, which is **strictly less than $1 - \alpha$** whenever $B(x) \ne 0$ (since $\mu \mapsto \Phi(z - \mu) - \Phi(-z - \mu)$ is strictly maximized at $\mu = 0$), whereas its limiting coverage for the smoothed pseudo-true target $m(x) + h _ {n}^{2}B(x)$—or for $m(x)$ itself under undersmoothing $n h _ {n}^{5} \to 0$ (`Theorem 19.10`)—equals $1 - \alpha$. Moreover, for any two distinct interior points $x _ {1} \ne x _ {2}$, $\mathop{\mathrm{cov}}\nolimits(\sqrt{nh}\widehat{g}(x _ {1}), \sqrt{nh}\widehat{g}(x _ {2})) = O(h) \to 0$ makes $\widehat{m}(x _ {1})$ and $\widehat{m}(x _ {2})$ asymptotically independent, so $\sup _ {x \in [\xi _ {1}, \xi _ {2}]}\vert\widehat{m}(x) - m(x) - h^{2}B(x)\vert/\sqrt{\widehat{V} _ {\widehat{m}(x)}}$ diverges at rate $\sqrt{2\log(1/h)}$ and (19.20) has asymptotic simultaneous coverage ${0}$ as a uniform band over $[\xi _ {1}, \xi _ {2}]$.

**Note.** Because smoothing bias $h^2 B(x)$ is not estimated in (19.20), at AIMSE-optimal bandwidths the interval covers the smoothed pseudo-true value $m(x) + h^2 B(x)$ rather than $m(x)$ pointwise. Section 19.17 Confidence Bands. Source passage: Ch_19/Ch_19.md, lines 682-690; manuscript p. 691.
