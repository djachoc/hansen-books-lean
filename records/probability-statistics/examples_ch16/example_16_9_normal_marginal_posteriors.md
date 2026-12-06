[Probability and Statistics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.9 normal marginal posteriors)

**Depends on:** Result (16.9 marginal posteriors under normal sampling)

**Statement.**
To illustrate, Figure 16.2 displays the marginal prior for $\mu$ and two marginal posteriors, the latter calculated with samples of size $n=10$ and $n=30$, respectively. The MLE are $\widehat{\mu}=1$ and $1 / \widehat{\sigma}^{2}=0.5$. The prior is NormalGamma(0,3,2,2). The marginal priors and posteriors are student t. The posterior means are marked by arrows from the posterior densities to the x-axis, showing how the posterior mean approaches the MLE as $n$ increases.

*[Figure 16.2: image not reproduced; see manuscript p. 326.]*

Figure 16.2: Posterior for Mean in Normal Model

Figure 16.3 displays the marginal prior for $\nu$ and two marginal posteriors, calculated with the same sample sizes, MLE, and prior. The marginal priors and posteriors are gamma distributions. The prior is diffuse so the posterior means are close to the MLE.

*[Figure 16.3: image not reproduced; see manuscript p. 327.]*

Figure 16.3: Posterior for Precision in Normal Model

**Note (addendum).** Mathematical completion: Under the prior $\mathop{\mathrm{NormalGamma}}\nolimits(0, 3, 2, 2)$, the marginal prior on $\mu$ is scaled $t _ {4}$ centered at ${0}$ with squared scale $2/(3 \cdot 2) = 1/3$ (`Result (16.6 scaled t marginal)`) and the marginal prior on $\nu$ is $\mathop{\mathrm{gamma}}\nolimits(2, 2)$ (mean ${1}$, variance ${1}/2$). With $\bar{X} _ {n} = 1$ and $\widehat{\sigma} _ {\mathrm{mle}}^{2} = 2$, the posterior means of $\mu$ are $\widehat{\mu} _ {\mathrm{Bayes}} = 10/13 \approx 0.7692$ ($n = 10$) and $30/33 = 10/11 \approx 0.9091$ ($n = 30$). Using the exact update of `Result (16.9 joint posterior of mean and precision)` ($\alpha _ {n} = n/2 + 2$, $\beta _ {n} = 2 + n + \frac{3n}{2(n + 3)}$), the marginal Student $t$ posteriors have $n + 2\alpha = 14$ and ${34}$ degrees of freedom (versus ${13}$ and ${33}$ printed), and the marginal precision posteriors are $\mathop{\mathrm{gamma}}\nolimits(7, 171/13)$ (mean $91/171 \approx 0.5322$ versus $13/24 \approx 0.5417$ printed) for $n = 10$ and $\mathop{\mathrm{gamma}}\nolimits(17, 367/11)$ (mean $187/367 \approx 0.5095$ versus $33/64 \approx 0.5156$ printed) for $n = 30$.

**Note.** Figure 16.2 is printed on the preceding folio. Its caption follows the paragraph that describes it in this entry. Section 16.9 Normal Sampling. Source passage: Ch_16/Ch_16.md, lines 461-461, 448-450, 463-467; manuscript p. 326-327.
