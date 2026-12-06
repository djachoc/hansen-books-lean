[Probability and Statistics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.4 truncated standardized mean)

**Depends on:** none

**Statement.**
Consider the example from Section 7.12. Recall that $\bar{X} _ {n} \leq 1$. This means that the standardized sample mean satisfies

$$
    \frac{\bar{X} _ {n}}{\sqrt{\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]}} \leq \sqrt{\frac{n p}{1-p}} .
$$

Suppose $p=1 /(n+1)$. The statistic is truncated at 1. It follows that the N(0, 1) approximation is not accurate, in particular in the right tail.

**Note (addendum).** Mathematical completion: For i.i.d. $X _ {1}, \dots, X _ {n}$ drawn from the two-point law of Section 7.12 / Theorem 7.9 ($ℙ[X _ {i} = 1] = 1 - p$ and $ℙ[X _ {i} = -(1 - p)/p] = p$, $p \in (0, 1){}$), one has $𝔼[X _ {i}] = (1 - p) - (1 - p) = 0$ and $\mathop{\mathrm{var}}\nolimits[X _ {i}] = 𝔼[X _ {i}^{2}] = (1 - p) + \frac{(1 - p)^{2}}{p} = \frac{1 - p}{p}$, so $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] = \frac{1 - p}{np}$. Since $X _ {i} \le 1$ almost surely, $\bar{X} _ {n} \le 1$ and the standardized mean $Z _ {n} := \sqrt{n}(\bar{X} _ {n} - 𝔼[X _ {i}])/\sqrt{\mathop{\mathrm{var}}\nolimits[X _ {i}]} = \bar{X} _ {n}/\sqrt{\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}]}$ satisfies $Z _ {n} \le \sqrt{np/(1 - p)}$ almost surely. Along $p _ {n} = 1/(n + 1)$, $\sqrt{np _ {n}/(1 - p _ {n})} = 1$, so $ℙ _ {F _ {n}}[Z _ {n} \le x] = 1$ for every $x \ge 1$ and $\sup _ {F} \vert ℙ _ {F}[Z _ {n} \le 1] - \Phi(1)\vert \ge 1 - \Phi(1) \approx 0.1587 \gt 0$ fails to vanish (indeed $1 - Z _ {n} = \frac{n + 1}{n}\sum _ {i=1}^{n} \mathbb{1}\lbrace X _ {i} = -n\rbrace \xrightarrow{d} \mathrm{Poisson}(1){}$). Theorem 9.5 is not contradicted along $\lbrace F _ {n}\rbrace$ because although $\mathop{\mathrm{var}}\nolimits _ {F _ {n}}[X] = n \ge 1$, for every $r \gt 2$ we have $𝔼 _ {F _ {n}}\vert X\vert^{r} = \frac{n}{n + 1} + \frac{n^{r}}{n + 1} \sim n^{r-1} \to \infty$, and the standardized Lyapunov ratio $n^{-(r-2)/2}𝔼 _ {F _ {n}}\vert X/\sqrt{\mathop{\mathrm{var}}\nolimits _ {F _ {n}}[X]}\vert^{r} \sim 1 \not\to 0$ (consistent with the Berry-Esseen bound of Chen, Goldstein, and Shao (2011, Theorem 3.4)).

**Note.** Section 7.12, in the proof of Theorem 7.9, specifies the two-point law used here. It places probability 1 − p at 1 and probability p at (p − 1)/p. Section 9.4 Uniform CLT. Source passage: Ch_09/Ch_09.md, lines 135-141; manuscript p. 181.

**Note (references).** (1) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7
