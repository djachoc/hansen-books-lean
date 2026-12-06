[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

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
