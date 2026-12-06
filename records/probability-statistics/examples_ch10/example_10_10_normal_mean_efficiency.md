[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.10 normal mean efficiency)

**Depends on:** Example (10.6 normal mean), Theorem 10.5, Definition 10.8, Definition 10.9

**Statement.**
**Example**: $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ with known $\sigma^{2}$. We first calculate the information. The second derivative of the log density is

$$
    \frac{d^{2}}{d \mu^{2}} \log f(x \mid \mu)=\frac{d^{2}}{d \mu^{2}}\left(-\frac{1}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{(x-\mu)^{2}}{2 \sigma^{2}}\right)=-\frac{1}{\sigma^{2}} .
$$

Hence $ℐ _ {\mu}=\sigma^{-2}$. Thus the CRLB is $\sigma^{2} / n$. The MLE is $\widehat{\mu}=\bar{X} _ {n}$ which is unbiased and has variance $\mathop{\mathrm{var}}\nolimits[\widehat{\mu}]=$ $\sigma^{2} / n$ which equals the CRLB. Hence this MLE is Cramér-Rao efficient.

**Note.** Section 10.10 Examples. Source passage: Ch_10/Ch_10.md, lines 678-684; manuscript p. 207.
