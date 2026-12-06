[Econometrics: records](../README.md) / [`examples_ch26`](README.md)

### Example (26.10 ordered choice threshold crossing)

**Depends on:** Definition (26.10 ordered response probit and logit), Result (26.10 ordered response marginal effects)

**Statement.**
To illustrate, Figure 26.3 displays how the response probabilities are determined. The figure plots the distribution function of latent utility $U^{\ast}$ with four thresholds $\alpha _ {1}, \alpha _ {2}, \alpha _ {3}$ and $\alpha _ {4}$ displayed on the x-axis. The response $Y$ is determined by $U^{\ast}$ crossing each threshold. Each threshold is mapped to a point on the y-axis. The probability of each outcome is marked on the y-axis as the difference between each probability crossing.

*[Figure 26.3: image not reproduced; see manuscript p. 845.]*
Figure 26.3: Ordered Choice

**Note (addendum).** Mathematical completion: With four strictly ordered thresholds $\alpha _ {1} \lt \alpha _ {2} \lt \alpha _ {3} \lt \alpha _ {4}$, the real line is partitioned into $J = 5$ ordered categories $(-\infty, \alpha _ {1}], (\alpha _ {1}, \alpha _ {2}], (\alpha _ {2}, \alpha _ {3}], (\alpha _ {3}, \alpha _ {4}], (\alpha _ {4}, \infty)$; conditional on $X = x$, the plotted CDF of $U^{\ast} = x'\beta + \varepsilon$ is $F _ {U^{\ast} \mid X=x}(u) = G(u - x'\beta)$, so increasing the linear index $x'\beta$ shifts the entire CDF curve horizontally to the right, strictly decreasing $P _ {1}(x) = G(\alpha _ {1} - x'\beta)$ and strictly increasing $P _ {5}(x) = 1 - G(\alpha _ {4} - x'\beta)$.

**Note.** Section 26.10 Ordered Response. Source passage: Ch_26/Ch_26.md, lines 542-545; manuscript p. 845.
