[Econometrics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.16 log transformation)

**Depends on:** Result (10.16 finite-sample percentile coverage)

**Statement.**
This argument has the following application. Suppose that the parameter of interest is $\theta=\exp (\mu)$ where $\mu=𝔼[Y]$ and suppose $Y$ has a pivotal symmetric distribution about $\mu$. Then even though $\widehat{\theta}= \exp (\bar{Y})$ does not have a symmetric distribution, the percentile interval applied to $\widehat{\theta}$ will have the correct coverage, because the monotonic transformation $\log (\widehat{\theta})$ has a pivotal symmetric distribution.

**Note (addendum).** Mathematical completion: Formally, if $Y _ 1, \dots, Y _ n$ are i.i.d. from a location family $Y _ i = \mu + \varepsilon _ i$ where $\varepsilon _ i$ has a known continuous distribution symmetric around ${0}$, then $\bar{Y} - \mu = \bar{\varepsilon}$ is an exact finite-sample symmetric pivot on $\psi(\theta) = \log \theta \in ℝ$ ($\theta = e^\mu \in (0, \infty){}$), so under the parametric location bootstrap $Y _ i^\ast = \bar{Y} + \varepsilon _ i^\ast$ (`Result (10.16 finite-sample percentile coverage)`) $C^{\mathrm{pc}}$ has exact finite-sample coverage $1 - \alpha$, while under the nonparametric bootstrap $Y _ i^\ast \sim F _ n$ it is invariant to $\exp(\cdot)$ and shares the exact coverage of $C^{\mathrm{pc}}$ for $\mu$.

**Note.** Section 10.16 Consistency of the Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 832-832; manuscript p. 279.
