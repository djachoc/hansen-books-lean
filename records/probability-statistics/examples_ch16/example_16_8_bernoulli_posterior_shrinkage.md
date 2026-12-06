[Probability and Statistics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.8 Bernoulli posterior shrinkage)

**Depends on:** Result (16.8 beta posterior for Bernoulli sampling)

**Statement.**
To illustrate, Figure 16.1 displays the prior beta $(5,5)$ and two posteriors, the latter calculated with samples of size $n=10$ and $n=30$, respectively, and MLE $\widehat{p}=0.8$ in each. The prior is centered at 0.5 with most probability mass in the center, indicating a prior belief that $p$ is close to $p$. Another way of viewing this is that the Bayes estimator will shrink the MLE towards 0.5. The posterior densities are skewed, with posterior means $\widehat{p}=0.65$ and $\widehat{p}=0.725$, marked by the arrows from the posterior densities to the x-axis. The posterior densities are a mix of the information in the prior and the MLE, with the latter receiving a greater weight with the larger sample size.

*[Figure 16.1: image not reproduced; see manuscript p. 323.]*

Figure 16.1: Posterior for Bernoulli Model

**Note (printed slip).** The text prints “a prior belief that $p$ is close to $p$”; read “a prior belief that $p$ is close to ${0.5}$”, matching the stated prior center.

**Note (addendum).** Mathematical completion: With symmetric prior $\mathop{\mathrm{beta}}\nolimits(5, 5)$ (mean ${5}/(5 + 5) = 0.5$, effective prior sample size $\alpha + \beta = 10$) and $\widehat{p} _ {\mathrm{mle}} = S _ {n}/n = 0.8$, $n = 10$ gives $S _ {10} = 8$, posterior $\mathop{\mathrm{beta}}\nolimits(13, 7)$, mean $\widehat{p} _ {\mathrm{Bayes}} = 13/20 = 0.65$, and mode $(13 - 1)/(20 - 2) = 2/3 \approx 0.667$, while $n = 30$ gives $S _ {30} = 24$, posterior $\mathop{\mathrm{beta}}\nolimits(29, 11)$, mean $\widehat{p} _ {\mathrm{Bayes}} = 29/40 = 0.725$, and mode $28/38 \approx 0.737$. Because a $\mathop{\mathrm{beta}}\nolimits(a, b)$ distribution has third central moment skewness $\frac{2(b - a)\sqrt{a + b + 1}}{(a + b + 2)\sqrt{ab}}$, $a \gt b$ implies both posteriors are negatively (left) skewed, with skewness magnitude shrinking from $-0.351$ ($n = 10$) to $-0.289$ ($n = 30$) in line with `Theorem 16.2`.

**Note.** Section 16.8 Bernoulli Sampling. Source passage: Ch_16/Ch_16.md, lines 322-326; manuscript p. 323.
