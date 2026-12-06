[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.10 conditional moments of residuals)

**Depends on:** Assumption 4.1, Assumption 4.2, Assumption 4.3, Result (4.6 conditional error covariance matrix)

**Regime.** i.i.d. linear regression with finite second moments; the scalar variance formula assumes conditional homoskedasticity; inherited: Assumptions 4.1–4.3

**Delivers.** conditional residual mean and covariance, including the leverage factor in the scalar variance

**Statement.**
In particular, for a single observation $i$ we can find the variance of $\widehat{e} _ {i}$ by taking the $i^{t h}$ diagonal element of (4.26). Since the $i^{t h}$ diagonal element of $𝑴$ is $1-h _ {i i}$ as defined in (3.40) we obtain

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{e} _ {i} \mid 𝑿\right]=𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]=\left(1-h _ {i i}\right) \sigma^{2} . \qquad (4.27)
$$

As this variance is a function of $h _ {i i}$ and hence $X _ {i}$ the residuals $\widehat{e} _ {i}$ are heteroskedastic even if the errors $e _ {i}$ are homoskedastic. Notice as well that (4.27) implies $\widehat{e} _ {i}^{2}$ is a biased estimator of $\sigma^{2}$.

**Referenced equations:**

$$
    h _ {i i}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} . \qquad (3.40)
$$

$$
    \widehat{𝒆}=𝑴 𝒀=𝑴(𝑿 \beta+𝒆)=𝑴 𝒆 \qquad (3.24)
$$

$$
    𝑫=\mathop{\mathrm{diag}}\nolimits\left(\sigma _ {1}^{2}, \ldots, \sigma _ {n}^{2}\right)=\left(\begin{array}{cccc}
    \sigma _ {1}^{2} & 0 & \cdots & 0 \cr
    0 & \sigma _ {2}^{2} & \cdots & 0 \cr
    \vdots & \vdots & \ddots & \vdots \cr
    0 & 0 & \cdots & \sigma _ {n}^{2}
    \end{array}\right) . \qquad (4.8)
$$

**Proof.**
What are some properties of the residuals $\widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta}$ and prediction errors $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {(-i)}$ in the context of the linear regression model?

Recall from (3.24) that we can write the residuals in vector notation as $\widehat{𝒆}=𝑴 𝒆$ where $𝑴=𝑰 _ {n}-$ $𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$ is the orthogonal projection matrix. Using the properties of conditional expectation

$$
    𝔼[\widehat{𝒆} \mid 𝑿]=𝔼[𝑴 𝒆 \mid 𝑿]=𝑴 𝔼[𝒆 \mid 𝑿]=0
$$

and

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{𝒆} \mid 𝑿]=\mathop{\mathrm{var}}\nolimits[𝑴 𝒆 \mid 𝑿]=𝑴 \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] 𝑴=𝑴 𝑫 𝑴 \qquad (4.25)
$$

where $𝑫$ is defined in (4.8).

We can simplify this expression under the assumption of conditional homoskedasticity

$$
    𝔼\left[e^{2} \mid X\right]=\sigma^{2} .
$$

In this case (4.25) simplifies to

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{𝒆} \mid 𝑿]=𝑴 \sigma^{2} . \qquad (4.26)
$$

**Note (addendum).** Mathematical completion (general heteroskedastic residual variance formula and singular covariance structure): Assume $n \ge k \ge 1$, `Assumption 4.1`, `Assumption 4.2`, and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event. Writing $𝑴 = 𝑰 _ {n} - 𝑷$ where $𝑷 = (P _ {i j}) = 𝑿(𝑿'𝑿)^{-1}𝑿'$ has diagonal leverages $P _ {i i} = h _ {i i}$ and satisfies $\sum _ {j=1}^{n}P _ {ij}^{2} = (𝑷^{2}) _ {ii} = P _ {ii} = h _ {ii}$ by symmetry and idempotence (`Theorem 3.3`), the $(i, i)$ diagonal entry of $\mathop{\mathrm{var}}\nolimits[\widehat{𝒆} \mid 𝑿] = 𝑴𝑫𝑴$ in (4.25) under **arbitrary heteroskedasticity** $𝑫 = \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{2}, \dots, \sigma _ {n}^{2})$ expands explicitly as $\mathop{\mathrm{var}}\nolimits[\widehat{e} _ {i} \mid 𝑿] = 𝔼[\widehat{e} _ {i}^{2} \mid 𝑿] = \sum _ {j=1}^{n}M _ {ij}^{2}\sigma _ {j}^{2} = (1 - h _ {ii})^{2}\sigma _ {i}^{2} + \sum _ {j \ne i}P _ {ij}^{2}\sigma _ {j}^{2} = (1 - 2h _ {ii})\sigma _ {i}^{2} + \sum _ {j=1}^{n}P _ {ij}^{2}\sigma _ {j}^{2}$! Under `Assumption 4.3` ($\sigma _ {j}^{2} \equiv \sigma^{2}$), $\sum _ {j=1}^{n}P _ {ij}^{2}\sigma^{2} = h _ {ii}\sigma^{2}$ immediately simplifies $(1 - 2h _ {ii})\sigma^{2} + h _ {ii}\sigma^{2} = (1 - h _ {ii})\sigma^{2}$ in (4.27) (equivalently via $𝑴𝑰 _ {n}𝑴 = 𝑴^{2} = 𝑴$). Note also that even under homoskedasticity, $\mathop{\mathrm{cov}}\nolimits(\widehat{e} _ {i}, \widehat{e} _ {j} \mid 𝑿) = -P _ {ij}\sigma^{2}$ ($i \ne j$) is generally nonzero and $\mathop{\mathrm{rank}}\nolimits(\mathop{\mathrm{var}}\nolimits[\widehat{𝒆} \mid 𝑿]) = \mathop{\mathrm{rank}}\nolimits(𝑴) = n - k \lt n$ whenever $\sigma^{2} \gt 0$ and $k \ge 1$.

**Note.** Section 4.10 applies the residual projection matrix to the error vector and then imposes homoskedasticity. Section 4.10 Residuals. Source passage: Ch_04/Ch_04.md, lines 594-600; proof lines 566-592; manuscript p. 109.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L224-L281)
