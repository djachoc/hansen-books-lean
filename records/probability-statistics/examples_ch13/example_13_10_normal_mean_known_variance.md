[Probability and Statistics: records](../README.md) / [`examples_ch13`](README.md)

### Example (13.10 normal mean known variance)

**Depends on:** Definition (13.10 likelihood ratio statistic for simple hypotheses), Theorem 13.1

**Statement.**
**Example**: $X \sim \mathrm{\nobreakspace N}\left(\theta, \sigma^{2}\right)$ with $\sigma^{2}$ known. The log-likelihood function is

$$
    \ell _ {n}(\theta)=-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(X _ {i}-\theta\right)^{2} .
$$

The likelihood ratio statistic for $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta=\theta _ {1}\gt\theta _ {0}$ is

$$
    \begin{aligned}
    \mathrm{LR} _ {n} & =2\left(\ell _ {n}\left(\theta _ {1}\right)-\ell _ {n}\left(\theta _ {0}\right)\right) \cr
    & =\frac{1}{\sigma^{2}} \sum _ {i=1}^{n}\left(\left(X _ {i}-\theta _ {0}\right)^{2}-\left(X _ {i}-\theta _ {1}\right)^{2}\right) \cr
    & =\frac{2 n}{\sigma^{2}} \bar{X} _ {n}\left(\theta _ {1}-\theta _ {0}\right)+\frac{n}{\sigma^{2}}\left(\theta _ {0}^{2}-\theta _ {1}^{2}\right) .
    \end{aligned}
$$

The test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\mathrm{LR} _ {n}\gt c$ for some $c$, which is the same as rejecting if

$$
    T=\sqrt{n}\left(\frac{\bar{X} _ {n}-\theta _ {0}}{\sigma}\right)\gt b
$$

for some $b$. Set $b=Z _ {1-\alpha}$ so that

$$
    ℙ\left[T\gt Z _ {\alpha} \mid \theta _ {0}\right]=1-\Phi\left(Z _ {1-\alpha}\right)=\alpha .
$$

We find that the likelihood ratio test of simple hypotheses for the normal model with known variance is identical to a t-test with known variance.

**Note (printed slip).** The null rejection probability prints ℙ[T > Zα &#124; θ₀] on the left; read ℙ[T > Z₁₋α &#124; θ₀], matching b = Z₁₋α and 1 − Φ(Z₁₋α) on the right.

**Note (addendum).** Mathematical completion: Requires ${\sigma \gt 0}$ and $\theta _ {1} \gt \theta _ {0}$. Expanding $(X _ {i} - \theta _ {0})^{2} - (X _ {i} - \theta _ {1})^{2} = 2X _ {i}(\theta _ {1} - \theta _ {0}) + \theta _ {0}^{2} - \theta _ {1}^{2}$ and substituting $\bar{X} _ {n} = \theta _ {0} + (\sigma/\sqrt{n})T$ with $\theta _ {0}^{2} - \theta _ {1}^{2} = -(\theta _ {1} - \theta _ {0})(\theta _ {1} + \theta _ {0})$ yields the exact affine identity $\mathrm{LR} _ {n} = \frac{2\sqrt{n}(\theta _ {1} - \theta _ {0})}{\sigma}T - \frac{n(\theta _ {1} - \theta _ {0})^{2}}{\sigma^{2}}$. Because $\theta _ {1} - \theta _ {0} \gt 0$ and ${\sigma \gt 0}$, the slope $\frac{2\sqrt{n}(\theta _ {1} - \theta _ {0})}{\sigma}$ is strictly positive, so $\mathrm{LR} _ {n} \gt c \iff T \gt b := \frac{\sigma c}{2\sqrt{n}(\theta _ {1} - \theta _ {0})} + \frac{\sqrt{n}(\theta _ {1} - \theta _ {0})}{2\sigma}$, and choosing $b = Z _ {1-\alpha}$ corresponds to $c = \frac{2\sqrt{n}(\theta _ {1} - \theta _ {0})}{\sigma}Z _ {1-\alpha} - \frac{n(\theta _ {1} - \theta _ {0})^{2}}{\sigma^{2}}$ (if instead $\theta _ {1} \lt \theta _ {0}$, the negative slope reverses the inequality to $T \lt b = Z _ {\alpha}$).

**Note.** Section 13.10 Likelihood Ratio Test for Simple Hypotheses. Source passage: Ch_13/Ch_13.md, lines 419-447; manuscript p. 285-286.
