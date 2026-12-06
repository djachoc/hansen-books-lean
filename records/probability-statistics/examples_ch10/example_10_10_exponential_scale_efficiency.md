[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.10 exponential scale efficiency)

**Depends on:** Example (10.3 exponential likelihood maximization), Example (10.8 exponential information equality), Definition 10.8, Definition 10.9

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. We have calculated that $ℐ _ {\lambda}=\lambda^{-2}$. Thus the Cramér-Rao lower bound is $\lambda^{2} / n$. We have also found that the MLE for $\theta$ is $\widehat{\theta}=\bar{X} _ {n}$. This is an unbiased estimator and $\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=n^{-1} \mathop{\mathrm{var}}\nolimits[X]=\lambda^{2} / n$ which equals the CRLB. Thus this MLE is Cramér-Rao efficient.

**Note (printed slip).** In 'the MLE for θ is θ̂ = X̄ₙ', read λ and λ̂ for θ and θ̂.

**Note.** Section 10.10 Examples. Source passage: Ch_10/Ch_10.md, lines 676-676; manuscript p. 207.
