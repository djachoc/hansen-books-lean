[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Result (13.17 uniform size control for the t-ratio)

**Depends on:** Definition (13.17 uniform asymptotic size), Definition (13.8 t statistic for a mean)

**Regime.** i.i.d. sampling, null mean fixed, a common absolute moment bound of order r > 2 and a common positive lower bound on the variance.

**Delivers.** Uniform asymptotic size α of the two-sided t-ratio test with normal critical value.

**Statement.**
In order for a test to control size we need to restrict the class of distributions. Let $ℱ$ denote the set of distributions such that for some $r\gt2, B\lt\infty$, and $\delta\gt0, 𝔼\vert X\vert^{r} \leq B$ and $\mathop{\mathrm{var}}\nolimits[X] \geq \delta$. Let $ℱ _ {0}$ be the subset satisfying $ℍ _ {0}: \theta=\theta _ {0}$. Then

$$
    \limsup _ {n \rightarrow \infty} \sup _ {F _ {0} \in ℱ _ {0}} ℙ\left[\vert T\vert\gt Z _ {1-\alpha / 2} \mid ℱ _ {0}\right]=\alpha .
$$

Thus a test based on the t-ratio has uniform asymptotic size $\alpha$.

**Proof.** Not proved in source.

**Note (printed slip).** The probability in the display conditions on the class ℱ₀. Read the conditioning argument as the individual law F₀ over which the supremum is taken.

**Note (addendum).** Mathematical completion (omitted proof of uniform asymptotic size $\alpha$): Complementing the printed slip $\mid F _ {0}$ inside $ℙ[\vert T\vert \gt Z _ {1-\alpha/2} \mid F _ {0}]$, assume $\alpha \in (0, 1)$ and $B \ge (\delta + \theta _ {0}^{2})^{r/2}$ so that $ℱ _ {0} \ne \emptyset$ (necessary by Lyapunov's inequality $(\delta + \theta _ {0}^{2})^{r/2} \le (𝔼[X^{2}])^{r/2} \le 𝔼\vert X\vert^{r} \le B$, and sufficient because the two-point law placing mass $\frac{1}{2}(1 \pm \theta _ {0}/a)$ at $\pm a$ with $a = \sqrt{\delta + \theta _ {0}^{2}}$ has mean $\theta _ {0}$, variance $\delta$, and $𝔼\vert X\vert^{r} = (\delta + \theta _ {0}^{2})^{r/2} \le B$; note also that $(r, B, \delta)$ are fixed constants defining $ℱ _ {0}$, as in `Theorem 9.5`). For any fixed $F _ {0} \in ℱ _ {0}$, `Theorem 13.3` gives $\lim _ {n \to \infty} ℙ _ {F _ {0}}[\vert T _ {n}\vert \gt Z _ {1-\alpha/2}] = \alpha$, so $\liminf _ {n \to \infty} \sup _ {F _ {0} \in ℱ _ {0}} ℙ _ {F _ {0}}[\vert T _ {n}\vert \gt Z _ {1-\alpha/2}] \ge \alpha$. Conversely, let $\lbrace F _ {0,n}\rbrace \subseteq ℱ _ {0}$ be any sequence of null laws (chosen along an arbitrary subsequence to approach the supremum within ${1}/n$), let $X _ {n,1}, \dots, X _ {n,n} \stackrel{\mathrm{i.i.d.}}{\sim} F _ {0,n}$ with $\sigma _ {n}^{2} := \mathop{\mathrm{var}}\nolimits[X _ {n,1}] \ge \delta \gt 0$, and set $U _ {n,i} := (X _ {n,i} - \theta _ {0})/\sigma _ {n}$. Then $𝔼[U _ {n,i}] = 0$, $\mathop{\mathrm{var}}\nolimits[U _ {n,i}] = 1$, and $𝔼\vert U _ {n,i}\vert^{r} \le 2^{r-1}(B + \vert\theta _ {0}\vert^{r})/\delta^{r/2} =: C _ {r} \lt \infty$. First, Lyapunov's condition (`Definition (9.2 Lyapunov's condition)`, `Result (9.2 Lyapunov condition implies the CLT)`, `Theorem 9.1`) holds since $n^{-r/2}\sum _ {i=1}^{n}𝔼\vert U _ {n,i}\vert^{r} \le C _ {r}n^{1 - r/2} \to 0$ ($r \gt 2$), yielding $S _ {n} := n^{-1/2}\sum _ {i=1}^{n}U _ {n,i} \xrightarrow{d} Z \sim \mathrm{N}(0, 1)$ (also immediate from `Theorem 9.5`). Second, set $W _ {n,i} := U _ {n,i}^{2} \ge 0$; since $r/2 \gt 1$ and $𝔼[W _ {n,i}^{r/2}] \le C _ {r}$ (`Theorem 9.6`; note $\mathop{\mathrm{var}}\nolimits[W _ {n,i}]$ may be infinite when $2 \lt r \lt 4$), truncating $W _ {n,i} = W _ {n,i}\mathbb{1}\lbrace W _ {n,i} \le M\rbrace + W _ {n,i}\mathbb{1}\lbrace W _ {n,i} \gt M\rbrace$ gives $𝔼[W _ {n,1}\mathbb{1}\lbrace W _ {n,1} \gt M\rbrace] \le C _ {r}M^{1 - r/2}$ (arbitrarily small for large $M$) by Markov's inequality (`Theorem 7.3`) on the tail sum and $\mathop{\mathrm{var}}\nolimits[\frac{1}{n}\sum _ {i=1}^{n}W _ {n,i}\mathbb{1}\lbrace W _ {n,i} \le M\rbrace] \le M^{2}/n \to 0$ by Chebyshev's inequality (`Theorem 7.1`) on the bounded part, proving $\frac{1}{n}\sum _ {i=1}^{n}U _ {n,i}^{2} \xrightarrow{p} 1$. Since $\bar{U} _ {n} = n^{-1/2}S _ {n} \xrightarrow{p} 0$, we obtain $s _ {n}^{2}/\sigma _ {n}^{2} = \frac{n}{n-1}(\frac{1}{n}\sum _ {i=1}^{n}U _ {n,i}^{2} - \bar{U} _ {n}^{2}) \xrightarrow{p} 1$, hence $ℙ[s _ {n} \gt 0] \to 1$ and $s _ {n}/\sigma _ {n} \xrightarrow{p} 1$. By `Theorem 8.7` and `Theorem 8.6`, $T _ {n} = S _ {n}/(s _ {n}/\sigma _ {n}) \xrightarrow{d} Z$ and $\vert T _ {n}\vert \xrightarrow{d} \vert Z\vert$, so $ℙ _ {F _ {0,n}}[\vert T _ {n}\vert \gt Z _ {1-\alpha/2}] \to \alpha$, establishing $\lim _ {n \to \infty} \sup _ {F _ {0} \in ℱ _ {0}} ℙ _ {F _ {0}}[\vert T _ {n}\vert \gt Z _ {1-\alpha/2}] = \alpha$ (and via scale invariance of $T _ {n}$ applied to $F _ {p,\eta}$ in `Result (13.17 failure of uniform size control)`, omitting any of $r \gt 2$, $𝔼\vert X\vert^{r} \le B$, or $\mathop{\mathrm{var}}\nolimits[X] \ge \delta$ reverts uniform size to ${1}$).

**Note.** Section 13.17 Asymptotic Uniformity. Source passage: Ch_13/Ch_13.md, lines 747-753; manuscript p. 293.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/UniformSizeTRatio.lean#L865-L940)
