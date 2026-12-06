[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.10 conditional moments of prediction errors)

**Depends on:** Result (4.10 conditional moments of residuals), Assumption 4.3

**Regime.** i.i.d. linear regression with finite second moments with conditional homoskedasticity for the last variance formula and the leave-one-out prediction errors defined; inherited: Assumptions 4.1–4.3

**Delivers.** conditional mean and covariance of leave-one-out prediction errors

**Statement.**
The variance of the $i^{t h}$ prediction error is then

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits\left[\widetilde{e} _ {i} \mid 𝑿\right] & =𝔼\left[\widetilde{e} _ {i}^{2} \mid 𝑿\right] \cr
    & =\left(1-h _ {i i}\right)^{-1}\left(1-h _ {i i}\right)\left(1-h _ {i i}\right)^{-1} \sigma^{2} \cr
    & =\left(1-h _ {i i}\right)^{-1} \sigma^{2} .
    \end{aligned}
$$

**Referenced equations:**

$$
    \widetilde{𝒆}=𝑴^{\ast} \widehat{𝒆} . \qquad (3.45)
$$

**Proof.**
Similarly, recall from (3.45) that the prediction errors $\widetilde{e} _ {i}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i}$ can be written in vector notation as $\widetilde{𝒆}=𝑴^{\ast} \widehat{𝒆}$ where $𝑴^{\ast}$ is a diagonal matrix with $i^{t h}$ diagonal element $\left(1-h _ {i i}\right)^{-1}$. Thus $\widetilde{𝒆}=𝑴^{\ast} 𝑴 𝒆$. We can calculate that

$$
    𝔼[\tilde{𝒆} \mid 𝑿]=𝑴^{\ast} 𝑴 𝔼[𝒆 \mid 𝑿]=0
$$

and

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{𝒆} \mid 𝑿]=𝑴^{\ast} 𝑴 \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] 𝑴 𝑴^{\ast}=𝑴^{\ast} 𝑴 𝑫 𝑴 𝑴^{\ast}
$$

which simplifies under homoskedasticity to

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{𝒆} \mid 𝑿]=𝑴^{\ast} 𝑴 𝑴 𝑴^{\ast} \sigma^{2}=𝑴^{\ast} 𝑴 𝑴^{\ast} \sigma^{2} .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\widetilde{𝒆} = 𝑴^{\ast}\widehat{𝒆}$ requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and the **strict leverage bound** $\bar{h} := \max _ {1 \le i \le n} h _ {ii} \lt 1$ on the conditioning event (equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-i)}) = k$ for every $i = 1, \dots, n$, since `Theorem A.1` item 8 gives $\det(𝑿'𝑿 - X _ {i}X _ {i}') = (1 - h _ {ii})\det(𝑿'𝑿)$; counterexample: in `Example (4.16 singleton dummy variable)` where $h _ {11} = 1$, $1 - h _ {11} = 0$ and $\widetilde{e} _ {1}$ does not exist). Under `Assumption 4.1`, `Assumption 4.2`, and $\bar{h} \lt 1$, reading the $i$-th diagonal entry of $𝑴^{\ast}𝑴𝑫𝑴𝑴^{\ast}$ gives the exact heteroskedastic second moment $𝔼[\widetilde{e} _ {i}^{2} \mid 𝑿] = (1 - h _ {ii})^{-2}\bigl[(1 - h _ {ii})^{2}\sigma _ {i}^{2} + \sum _ {j \ne i}P _ {ij}^{2}\sigma _ {j}^{2}\bigr] = \sigma _ {i}^{2} + (1 - h _ {ii})^{-2}\sum _ {j \ne i}P _ {ij}^{2}\sigma _ {j}^{2} \ge \sigma _ {i}^{2}$, which under `Assumption 4.3` ($\sigma _ {j}^{2} \equiv \sigma^{2}$, using $\sum _ {j \ne i}P _ {ij}^{2} = h _ {ii} - h _ {ii}^{2} = h _ {ii}(1 - h _ {ii}){}$) reduces to $\sigma^{2} + (1 - h _ {ii})^{-1}h _ {ii}\sigma^{2} = (1 - h _ {ii})^{-1}\sigma^{2}$.

**Note.** Section 4.10 scales the residual vector by the diagonal matrix of inverse leverage adjustments. Section 4.10 Residuals. Source passage: Ch_04/Ch_04.md, lines 620-628; proof lines 602-618; manuscript p. 109.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L283-L351)
