[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example (14.10 serially uncorrelated non-MDS)

**Depends on:** Definition 14.4, Definition (14.9 information set and conditional expectation)

**Statement.**
A process that is serially uncorrelated, however, is not necessarily a MDS. Take the process $e _ {t}=u _ {t}+$ $u _ {t-1} u _ {t-2}$ with $u _ {t}$ i.i.d. $\mathrm{N}(0,1)$. The process $e _ {t}$ is not a MDS because $𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=u _ {t-1} u _ {t-2} \neq 0$. However,

$$
    \begin{aligned}
    \mathop{\mathrm{cov}}\nolimits\left(e _ {t}, e _ {t-1}\right) & =𝔼\left[e _ {t} e _ {t-1}\right] \cr
    & =𝔼\left[\left(u _ {t}+u _ {t-1} u _ {t-2}\right)\left(u _ {t-1}+u _ {t-2} u _ {t-3}\right)\right] \cr
    & =𝔼\left[u _ {t} u _ {t-1}+u _ {t} u _ {t-2} u _ {t-3}+u _ {t-1}^{2} u _ {t-2}+u _ {t-1} u _ {t-2}^{2} u _ {t-3}\right] \cr
    & =𝔼\left[u _ {t}\right] 𝔼\left[u _ {t-1}\right]+𝔼\left[u _ {t}\right] 𝔼\left[u _ {t-2}\right] 𝔼\left[u _ {t-3}\right] \cr
    & +𝔼\left[u _ {t-1}^{2}\right] 𝔼\left[u _ {t-2}\right]+𝔼\left[u _ {t-1}\right] 𝔼\left[u _ {t-2}^{2}\right] 𝔼\left[u _ {t-3}\right] \cr
    & =0 .
    \end{aligned}
$$

Similarly, $\mathop{\mathrm{cov}}\nolimits\left(e _ {t}, e _ {t-k}\right)=0$ for $k \neq 0$. Thus $e _ {t}$ is serially uncorrelated.

**Note (addendum).** Mathematical completion: For $e _ t = u _ t + u _ {t-1}u _ {t-2}$ with $u _ t \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, the printed proof shows $𝔼[e _ t \mid ℱ _ {t-1}^u] = u _ {t-1}u _ {t-2} \ne 0$ relative to the larger shock filtration $ℱ _ {t-1}^u := \sigma(u _ {t-1}, u _ {t-2}, \dots)$. Crucially, $e _ t$ also fails to be an MDS with respect to its *own* natural filtration $ℱ _ {t-1}^e := \sigma(e _ {t-1}, e _ {t-2}, \dots)$: multiplying $e _ t = u _ t + u _ {t-1}u _ {t-2}$ by the $ℱ _ {t-1}^e$-measurable product $e _ {t-1}e _ {t-2} = (u _ {t-1} + u _ {t-2}u _ {t-3})(u _ {t-2} + u _ {t-3}u _ {t-4})$ and taking expectations, every cross-term containing an odd power of $u _ t$, $u _ {t-3}$, or $u _ {t-4}$ vanishes by independence and $𝔼[u _ s] = 0$, leaving $𝔼[e _ t e _ {t-1}e _ {t-2}] = 𝔼[(u _ {t-1}u _ {t-2}) \cdot u _ {t-1} \cdot u _ {t-2}] = 𝔼[u _ {t-1}^2]𝔼[u _ {t-2}^2] = 1 \ne 0$; by the tower property, $𝔼\big[𝔼[e _ t \mid ℱ _ {t-1}^e]e _ {t-1}e _ {t-2}\big] = 1 \ne 0$, proving $ℙ(𝔼[e _ t \mid ℱ _ {t-1}^e] \ne 0) \gt 0$, whereas for all $k \ge 1$, $\mathop{\mathrm{cov}}\nolimits(e _ t, e _ {t-k}) = 0$ (for $k = 2$, $𝔼[(u _ t + u _ {t-1}u _ {t-2})(u _ {t-2} + u _ {t-3}u _ {t-4})] = 0$, and for $k \ge 3$ the index sets $\lbrace t, t-1, t-2\rbrace$ and $\lbrace t-k, t-k-1, t-k-2\rbrace$ are disjoint).

**Note.** Section 14.10 Martingale Difference Sequences. Source passage: Ch_14/Ch_14.md, lines 371-384; manuscript p. 456.
