[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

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
