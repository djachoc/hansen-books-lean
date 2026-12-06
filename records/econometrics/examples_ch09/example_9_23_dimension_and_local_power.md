[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.23 dimension and local power)

**Depends on:** Theorem 9.11

**Statement.**
Figure 9.3(b) plots $\pi(\lambda)$ as a function of $\lambda$ for $q=1, q=2$, and $q=3$, and $\alpha=0.05$. The asymptotic power functions are monotonically increasing in $\lambda$ and asymptote to one.

Figure 9.3(b) also shows the power loss for fixed non-centrality parameter $\lambda$ as the dimensionality of the test increases. The power curves shift to the right as $q$ increases, resulting in a decrease in power. This is illustrated by the dashed line at 50\% power. The dashed line crosses the three power curves at $\lambda=3.85(q=1), \lambda=4.96(q=2)$, and $\lambda=5.77(q=3)$. The ratio of these $\lambda$ values correspond to the relative sample sizes needed to obtain the same power. Thus increasing the dimension of the test from $q=1$ to $q=2$ requires a 28\% increase in sample size, or an increase from $q=1$ to $q=3$ requires a 50\% increase in sample size, to maintain 50\% power.

**Note (addendum).** Mathematical completion: The strict rightward shift of the power curves as $q$ increases for fixed ${\lambda \gt 0}$ and $\alpha \in (0, 1)$ is a general theorem of Das Gupta and Perlman (1974, Theorem 2.1): $\pi _ {q}(\lambda) = ℙ[\chi _ {q}^{2}(\lambda) \gt G _ {q}^{-1}(1 - \alpha)]$ is **strictly decreasing** in $q \ge 1$ for every ${\lambda \gt 0}$ and $\alpha \in (0, 1)$ (in particular, adding $q - q _ {1}$ true nuisance restrictions with orthogonal estimator errors leaves $\lambda = h^{\prime}𝑽 _ {\theta}^{-1}h$ unchanged while increasing degrees of freedom from $q _ {1}$ to $q$, strictly reducing local power). Numerically, solving $ℙ[\chi _ {q}^{2}(\lambda _ {q}) \gt G _ {q}^{-1}(0.95)] = 0.50$ yields $\lambda _ {1} \approx 3.8415$ (printed ${3.85}$), $\lambda _ {2} \approx 4.9570 \simeq 4.96$, and $\lambda _ {3} \approx 5.7662 \simeq 5.77$, with exact ratios $\lambda _ {2}/\lambda _ {1} \approx 1.290$ ($4.96/3.85 \approx 1.288$, roughly $28{\char"25}\text{–}29{\char"25}$) and $\lambda _ {3}/\lambda _ {1} \approx 1.501 \simeq 1.50$ ($50{\char"25}$ sample-size increase, since $\lambda = n(\theta _ {n} - \theta _ {0})^{\prime}𝑽 _ {\theta}^{-1}(\theta _ {n} - \theta _ {0})$ scales linearly with $n$ for fixed $(\theta _ {n} - \theta _ {0}, 𝑽 _ {\theta}){}$).

**Note.** Section 9.23 Asymptotic Local Power, Vector Case. Source passage: Ch_09/Ch_09.md, lines 1071-1073; manuscript p. 250.

**Note (references).** (1) Das Gupta, Somesh and Michael D. Perlman (1974): “Power of the noncentral F-test: Effect of additional variates on Hotelling's T²-test,” *Journal of the American Statistical Association*, 69, 174-180. · [DOI 10.1080/01621459.1974.10480147](https://doi.org/10.1080/01621459.1974.10480147)
