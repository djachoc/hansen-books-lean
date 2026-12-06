[Probability and Statistics: records](../README.md) / [`examples_ch13`](README.md)

### Example (13.5 normal power function)

**Depends on:** Theorem 13.1, Result (13.5 one-sided power and size), Definition 13.5, Definition 13.7

**Statement.**
Figure 13.5 illustrates a null sampling distribution and critical region for a test with 5\% size. The critical region $T\gt c$ is shaded and has 5\% of the probability mass. The acceptance region $T \leq c$ is unshaded and has 95\% of the probability mass.

*[Figure 13.6: image not reproduced; see manuscript p. 279.]*

Figure 13.6: Sampling Distribution Under the Alternative for a One-Sided Test

The power of the test is

$$
    \pi(F)=1-G\left(G _ {0}^{-1}(1-\alpha) \mid F\right) .
$$

This depends on $\alpha$ and the distribution $F$. For illustration again take the case of a normal sample mean where $G(x \mid F)=\Phi((x-\theta) / \sigma)$. In this case the power equals

$$
    \begin{aligned}
    \pi(F) & =1-\Phi\left(\left(\sigma Z _ {1-\alpha}-\theta\right) / \sigma\right) \cr
    & =1-\Phi\left(Z _ {1-\alpha}-\theta / \sigma\right) .
    \end{aligned}
$$

Given $\alpha$ this is a monotonically increasing function of $\theta / \sigma$. The power of the test is the probability of rejection when the alternative hypothesis is true. We see from this expression that the power is increasing as $\theta$ increases and as $\sigma$ decreases.

Figure 13.6 illustrates the sampling distribution under one value of the alternative. The density marked $\text{"}\mathrm{F} _ {0}$" is the null distribution. The density marked $\text{"}\mathrm{F} _ {1}$" is the distribution under the alternative hypothesis. The critical region is the shaded region. The dark shaded region is 5\% of the probability mass of the critical region under the null. The full shaded region is the probability mass of the critical region under this alternative, and in this case equals 37\%. This means that for this particular alternative $\theta _ {1}$ the power of the test equals 37\% – the probability of rejecting the null is slightly higher than one in three.

*[Figure 13.7: image not reproduced; see manuscript p. 280.]*

Figure 13.7: Power Function

In Figure 13.7 we plot the normal power function as a function of $\theta / \sigma$ for $\alpha=0.1,0.05$ and 0.005. At $\theta / \sigma=0$ the function equals the size $\alpha$. The power function is monotonically increasing in $\theta / \sigma$ and asymptotes to 1. The three power functions are strictly ranked. This shows how increasing the size of the test (the probability of a Type I error) increases the power (the complement of the probability of a Type II error). In particular, you can see that the power of the test with size 0.005 is much lower than the other power functions.

**Note (printed slip).** In the discussion of Figure 13.6, the text calls the dark shaded area “5% of the probability mass of the critical region under the null”; read 5% of the total probability mass under the null (the entire null probability mass of the critical region).

**Note (addendum).** Mathematical completion: Here $\theta _ {0} = 0$, ${\sigma \gt 0}$ is the standard deviation of the normal statistic $T \sim \mathrm{N}(\theta, \sigma^{2})$ (e.g., $\sigma = \sigma _ {X}/\sqrt{n}$ for an i.i.d. sample mean), and $\delta := \theta/\sigma$. Writing $\pi(\theta, \sigma) = 1 - \Phi(Z _ {1-\alpha} - \delta) = \Phi(\delta - Z _ {1-\alpha})$, since $\Phi^{\prime}(u) = \phi(u) = (2\pi)^{-1/2}e^{-u^{2}/2} \gt 0$ on $ℝ$ (`Definition (5.2 standard normal distribution function)`), we have $\partial \pi / \partial \delta = \phi(Z _ {1-\alpha} - \delta) \gt 0$ for all $\delta \in ℝ$ (so $\pi$ is strictly increasing in $\theta$ for every ${\sigma \gt 0}$, with $\lim _ {\delta \to -\infty} \pi = 0$, $\pi\big\vert _ {\delta=0} = \alpha$, and $\lim _ {\delta \to +\infty} \pi = 1$). However, $\partial \pi / \partial \sigma = -\phi(Z _ {1-\alpha} - \theta/\sigma)(\theta/\sigma^{2})$, so the claim that power increases as $\sigma$ decreases holds specifically on the one-sided alternative region ${\theta \gt 0}$ (for ${\theta \lt 0}$, rejection probability decreases toward ${0}$ as ${\sigma \downarrow 0}$). Finally, for $0 \lt \alpha _ {1} \lt \alpha _ {2} \lt 1$, strict monotonicity of $\Phi^{-1}$ gives $Z _ {1-\alpha _ {1}} \gt Z _ {1-\alpha _ {2}}$, hence $1 - \Phi(Z _ {1-\alpha _ {1}} - \delta) \lt 1 - \Phi(Z _ {1-\alpha _ {2}} - \delta)$ for every $\delta \in ℝ$ (and in Figure 13.6, $37{\char"25}$ power at $\alpha = 0.05$ corresponds to $\theta _ {1}/\sigma = Z _ {0.95} - \Phi^{-1}(0.63) \approx 1.3130$).

**Note.** Figure 13.5 appears on folio 278. Figures 13.6 and 13.7 appear on folios 279 and 280. Section 13.5 One-Sided Tests. Source passage: Ch_13/Ch_13.md, lines 194-223; manuscript p. 279-280.
