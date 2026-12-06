[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.22 sample size for equal power)

**Depends on:** Definition (9.22 asymptotic local power), Result (9.22 standardized local departure)

**Statement.**
The difference between power functions can be measured either vertically or horizontally. For example, in Figure 9.3(a) there is a vertical dashed line at $\delta=1$, showing that the asymptotic local power function $\pi(\delta)$ equals 26\% for $\alpha=0.0$, and 9\% for $\alpha=0.01$. This is the difference in power across tests of differing size, holding fixed the parameter in the alternative.

A horizontal comparison can also be illuminating. To illustrate, in Figure 9.3(a) there is a horizontal dashed line at 50\% power. 50\% power is a useful benchmark as it is the point where the test has equal odds of rejection and acceptance. The dotted line crosses the two power curves at $\delta=1.65(\alpha=0.05)$ and $\delta=2.33(\alpha=0.01)$. This means that the parameter $\theta$ must be at least 1.65 standard errors above the hypothesized value for a one-sided 5\% test to have 50\% (approximate) power, and 2.33 standard errors for a one-sided 1\% test.

The ratio of these values (e.g. ${2.33} / 1.65=1.41$ ) measures the relative parameter magnitude needed to achieve the same power. (Thus, for a 1\% size test to achieve 50\% power, the parameter must be 41\% larger than for a 5\% size test.) Even more interesting, the square of this ratio (e.g. $1.41^{2}=2$ ) is the increase in sample size needed to achieve the same power under fixed parameters. That is, to achieve 50\% power, a 1\% size test needs twice as many observations as a 5\% size test. This interpretation follows by the following informal argument. By definition and (9.17) $\delta=h / \sqrt{V _ {\theta}}=\sqrt{n}\left(\theta _ {n}-\theta _ {0}\right) / \sqrt{V _ {\theta}}$. Thus holding $\theta$ and $V _ {\theta}$ fixed, $\delta^{2}$ is proportional to $n$.

**Referenced equations:**

$$
    \theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h \qquad (9.17)
$$

**Note (printed slip).** The text says the local power at δ = 1 “equals 26% for α = 0.0”; read α = 0.05, the 5% test of the preceding paragraph.

**Note (addendum).** Mathematical completion: More generally, for any target local power $\pi^{\ast} \in (\alpha, 1)$, inverting $\Phi(\delta - \Phi^{-1}(1 - \alpha)) = \pi^{\ast}$ gives the required standardized departure $\delta(\alpha, \pi^{\ast}) = \Phi^{-1}(1 - \alpha) + \Phi^{-1}(\pi^{\ast})$ and approximate sample size $n(\alpha, \pi^{\ast}) = \frac{V _ {\theta}}{(\theta - \theta _ {0})^{2}}[\Phi^{-1}(1 - \alpha) + \Phi^{-1}(\pi^{\ast})]^{2}$; at $\pi^{\ast} = 0.50$ ($\Phi^{-1}(0.50) = 0$), $\delta(0.05, 0.50) = \Phi^{-1}(0.95) \approx 1.64485 \simeq 1.65$ and $\delta(0.01, 0.50) = \Phi^{-1}(0.99) \approx 2.32635 \simeq 2.33$ (with $\pi _ {0.01}(1) = \Phi(1 - 2.32635) \approx 0.0924 \simeq 9{\char"25}$), giving ratio $2.32635/1.64485 \approx 1.41432 \simeq 1.41$ and sample-size factor $(1.41432)^{2} \approx 2.0003 \simeq 2$.

**Note.** Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 997-1001; manuscript p. 248-249.
