[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition (13.8 t statistic for a mean)

**Depends on:** Definition (13.3 test statistic and critical value), Definition (13.2 one-sided and two-sided alternatives)

**Statement.**
We start by considering tests for the mean. Let $\mu=𝔼[X]$ and consider the hypothesis $ℍ _ {0}: \mu=\mu _ {0}$. The t-statistic for $ℍ _ {0}$ is

$$
    T=\frac{\bar{X} _ {n}-\mu _ {0}}{\sqrt{s^{2} / n}}
$$

where $\bar{X} _ {n}$ is the sample mean and $s^{2}$ is the sample variance. The decision depends on the alternative. For the one-sided alternative $ℍ _ {1}: \mu\gt\mu _ {0}$ the test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $T\gt c$ for some $c$. For the one-sided alternative $ℍ _ {1}: \mu\lt\mu _ {0}$ the test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $T\lt c$. For the two-sided alternative $ℍ _ {1}: \mu \neq \mu _ {0}$ the test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\vert T\vert\gt c$, or equivalently if $T^{2}\gt c^{2}$.

If the variance $\sigma^{2}$ is known it can be substituted in the formula for $T$. In this case some textbooks call $T$ a $z$-statistic.

**Note (addendum).** Mathematical completion: Defining the unbiased sample variance $s^{2} = \frac{1}{n-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2}$ requires sample size $n \ge 2$, and forming $T = (\bar{X} _ {n} - \mu _ {0})/\sqrt{s^{2}/n}$ requires $s^{2} \gt 0$ (which holds with probability ${1}$ when $X _ {i}$ has a continuous distribution, whereas discrete laws have $ℙ[s^{2} = 0] \gt 0$ and require an explicit measurable convention on $\lbrace s^{2} = 0\rbrace$; similarly, the known-variance $z$-statistic requires ${\sigma \gt 0}$, and the affine rewrite $\bar{X} _ {n} \gt \mu _ {0} + c\sqrt{s^{2}/n}$ agrees with $T \gt c$ on $\lbrace s^{2} \gt 0\rbrace$). Finally, the equivalence $\lbrace\vert T\vert \gt c\rbrace = \lbrace T^{2} \gt c^{2}\rbrace$ requires $c \ge 0$.

**Note.** Section 13.8 t Test with Normal Sampling. Source passage: Ch_13/Ch_13.md, lines 285-293; manuscript p. 283.
