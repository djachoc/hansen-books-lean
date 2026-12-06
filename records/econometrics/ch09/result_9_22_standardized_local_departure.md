[Econometrics: records](../README.md) / [`ch09`](README.md)

### Result (9.22 standardized local departure)

**Depends on:** Definition (9.22 local alternatives)

**Regime.** Scalar local alternatives with the stated standard-error approximation.

**Delivers.** A standard-error interpretation of the local power parameter.

**Statement.**
The coefficient $\delta$ can be interpreted as the parameter deviation measured as a multiple of the standard error $s(\widehat{\theta})$.

**Proof.**
To see this, recall that $s(\widehat{\theta})=n^{-1 / 2} \sqrt{\widehat{V} _ {\theta}} \simeq n^{-1 / 2} \sqrt{V _ {\theta}}$ and then note that

$$
    \delta=\frac{h}{\sqrt{V _ {\theta}}} \simeq \frac{n^{-1 / 2} h}{s(\widehat{\theta})}=\frac{\theta _ {n}-\theta _ {0}}{s(\widehat{\theta})} .
$$

Thus $\delta$ approximately equals the deviation $\theta _ {n}-\theta _ {0}$ expressed as multiples of the standard error $s(\widehat{\theta})$. Thus as we examine Figure 9.3(a) we can interpret the power function at $\delta=1$ (e.g. 26\% for a 5\% size test) as the power when the parameter $\theta _ {n}$ is one standard error above the hypothesized value.

**Note (addendum).** Mathematical completion: Under the triangular-array conditions of `Theorem 9.10` ($\widehat{V} _ {\theta} \xrightarrow{p} V _ {\theta} \gt 0$ under $ℙ _ {n}$ and $\theta _ {n} - \theta _ {0} = n^{-1/2}h$), the heuristic approximation $\simeq$ is an exact convergence-in-probability identity: $\frac{\theta _ {n} - \theta _ {0}}{s(\widehat{\theta})} = \frac{n^{-1/2}h}{n^{-1/2}\sqrt{\widehat{V} _ {\theta}}} = \frac{h}{\sqrt{\widehat{V} _ {\theta}}} \xrightarrow{p} \frac{h}{\sqrt{V _ {\theta}}} = \delta$ by `Theorem 6.6` (with exact ratio $\frac{(\theta _ {n} - \theta _ {0})/s(\widehat{\theta})}{\delta} = \sqrt{V _ {\theta}/\widehat{V} _ {\theta}} = 1 + o _ {p}(1)$ whenever $h \neq 0$). At $\alpha = 0.05$ ($c = \Phi^{-1}(0.95) \approx 1.64485$) and $\delta = 1$, $\pi(1) = \Phi(1 - 1.64485) \approx 0.25951 \simeq 26{\char"25}$.

**Note.** The paragraph uses the standard-error approximation and local sequence, then interprets a departure of one standard error. Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 987-987; proof lines 988-994; manuscript p. 248.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L2948-L3007)
