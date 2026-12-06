[Econometrics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.11

**Depends on:** Definition 11.2, Theorem 5.7

**Regime.** Central Wishart random matrix W ~ W_m(n, Sigma) (mean-zero normal rows, n >= m, Sigma > 0) and nonzero deterministic vector alpha in R^m.

**Delivers.** Exact scaled chi-square distribution (alpha' W^{-1} alpha)^{-1} ~ chi^2\_{n - m + 1} / (alpha' Sigma^{-1} alpha).

**Statement.**
**Theorem 11.11** If $W \sim W _ {m}(n, \Sigma)$ then for $m \times 1 \alpha,\left(\alpha^{\prime} W^{-1} \alpha\right)^{-1} \sim \frac{\chi _ {n-m+1}^{2}}{\alpha^{\prime} \Sigma^{-1} \alpha}$.

**Proof.**
To prove this, note that without loss of generality we can take $\Sigma=𝑰 _ {m}$ and $\alpha^{\prime} \alpha=1$. Let $𝑯$ be $m \times m$ orthonormal with first row equal to $\alpha$. so that $𝑯 \alpha=\binom{1}{0}$. Since the distribution of $𝒀$ and $𝒀 𝑯$ are identical we can without loss of generality set $\alpha=\binom{1}{0}$. Partition $𝒀=\left[𝒀 _ {1}, 𝒀 _ {2}\right]$ where $𝒀 _ {1}$ is $n \times 1, 𝒀 _ {2}$ is $n \times(m-1)$, and they are independent. Then

$$
    \begin{aligned}
    \left(\alpha^{\prime} W^{-1} \alpha\right)^{-1} & =\left(\left(\begin{array}{ll}
    1 & 0
    \end{array}\right)\left(\begin{array}{ll}
    𝒀 _ {1}^{\prime} 𝒀 _ {1} & 𝒀 _ {1}^{\prime} 𝒀 _ {2} \cr
    𝒀 _ {2}^{\prime} 𝒀 _ {1} & 𝒀 _ {2}^{\prime} 𝒀 _ {2}
    \end{array}\right)^{-1}\binom{1}{0}\right)^{-1} \cr
    & =𝒀 _ {1}^{\prime} 𝒀 _ {1}-𝒀 _ {1}^{\prime} 𝒀 _ {2}\left(𝒀 _ {2}^{\prime} 𝒀 _ {2}\right)^{-1} 𝒀 _ {2}^{\prime} 𝒀 _ {1} \cr
    & =𝒀 _ {1}^{\prime} 𝑴 _ {2} 𝒀 _ {1} \sim \chi _ {n-(m-1)}^{2}
    \end{aligned}
$$

where $𝑴 _ {2}=𝑰 _ {m-1}-𝒀 _ {2}\left(𝒀 _ {2}^{\prime} 𝒀 _ {2}\right)^{-1} 𝒀 _ {2}^{\prime}$. The final distributional equality holds conditional on $𝒀 _ {2}$ by the same argument in the proof of Theorem 5.7. Since this does not depend on $𝒀 _ {2}$ it is the unconditional distribution as well. This establishes the stated result.

**Note (printed slip).** In the proof, the idempotent residual projection matrix is printed as $𝑴 _ {2}=𝑰 _ {m-1}-𝒀 _ {2}\left(𝒀 _ {2}^{\prime}𝒀 _ {2}\right)^{-1}𝒀 _ {2}^{\prime}$; since $𝒀 _ {2}$ is $n\times(m-1)$, read $𝑴 _ {2}=𝑰 _ {n}-𝒀 _ {2}\left(𝒀 _ {2}^{\prime}𝒀 _ {2}\right)^{-1}𝒀 _ {2}^{\prime}$ (and the first row of $𝑯$ is $\alpha^{\prime}$).

**Note (addendum).** Mathematical completion: Three implicit hypotheses are required for the statement and proof: (1) $W = 𝒀^{\prime}𝒀 \sim W _ {m}(n, \Sigma)$ is **central** Wishart ($\bar{\mu} = 0$ in `Definition 11.2`; for noncentral Wishart at $m = 1, \Sigma = 1, \alpha = 1$, $(\alpha^{\prime}W^{-1}\alpha)^{-1} = W \sim \chi _ {n}^{2}(\delta) \ne \chi _ {n}^{2}$ for ${\delta \gt 0}$), (2) ${\Sigma \gt 0}$ and **$n \ge m \ge 1$** (if $n \lt m$, $\mathop{\mathrm{rank}}\nolimits(W) \le n \lt m$ so $W^{-1}$ never exists!), and (3) $\alpha \in ℝ^{m} \setminus \lbrace0\rbrace$ (if $\alpha = 0$, $0^{-1}$ is undefined). *Completion of skipped steps in the proof* (cf. Gupta and Nagar (1999, Corollary 3.3.13.1)): First, write $𝒀 = \widetilde{𝒀}\Sigma^{1/2}$ with $\widetilde{𝒀} \sim \mathrm{N} _ {n,m}(0, 𝑰 _ {n} \otimes 𝑰 _ {m})$ and $\widetilde{W} := \widetilde{𝒀}^{\prime}\widetilde{𝒀} = \Sigma^{-1/2}W\Sigma^{-1/2} \sim W _ {m}(n, 𝑰 _ {m})$ ($ℙ(\widetilde{W} \gt 0) = 1$ since $n \ge m$), and set $u := \Sigma^{-1/2}\alpha/\Vert\Sigma^{-1/2}\alpha\Vert$ ($\Vert u\Vert = 1$, since $\alpha^{\prime}\Sigma^{-1}\alpha \gt 0$); then $\alpha^{\prime}W^{-1}\alpha = (\alpha^{\prime}\Sigma^{-1}\alpha)(u^{\prime}\widetilde{W}^{-1}u)$, justifying the reduction to $\Sigma = 𝑰 _ {m}$ and $\Vert\alpha\Vert = 1$. Second, choose $𝑯 \in O(m)$ whose first *column* is $\alpha$ (so $𝑯e _ {1} = \alpha$ for $e _ {1} = (1, 0^{\prime})^{\prime}$, aligning with $𝒀^{\ast} := \widetilde{𝒀}𝑯 \sim \mathrm{N} _ {n,m}(0, 𝑰 _ {n} \otimes 𝑰 _ {m})$ since $\alpha^{\prime}\widetilde{W}^{-1}\alpha = e _ {1}^{\prime}(𝒀^{\ast\prime}𝒀^{\ast})^{-1}e _ {1}$). Third, for $m = 1$, $(e _ {1}^{\prime}(𝒀^{\ast\prime}𝒀^{\ast})^{-1}e _ {1})^{-1} = 𝒀 _ {1}^{\prime}𝒀 _ {1} \sim \chi _ {n}^{2}$; for $m \ge 2$, $n \ge m \gt m - 1$ implies $ℙ(𝒀 _ {2}^{\prime}𝒀 _ {2} \gt 0) = 1$, and on this $\text{probability-}{1}$ event `Result (A.6 partitioned matrix inverse)` gives $[(W^{\ast})^{-1}] _ {11}^{-1} = 𝒀 _ {1}^{\prime}𝑴 _ {2}𝒀 _ {1}$ where $𝑴 _ {2} = 𝑰 _ {n} - 𝒀 _ {2}(𝒀 _ {2}^{\prime}𝒀 _ {2})^{-1}𝒀 _ {2}^{\prime}$ is symmetric idempotent of rank $\mathop{\mathrm{tr}}\nolimits(𝑴 _ {2}) = n - (m - 1) = n - m + 1$. Since $𝒀 _ {1} \sim \mathrm{N} _ {n}(0, 𝑰 _ {n})$ is independent of $𝒀 _ {2}$, conditional on $𝒀 _ {2}$ orthogonal diagonalization of $𝑴 _ {2}$ (`Theorem A.3`) yields $𝒀 _ {1}^{\prime}𝑴 _ {2}𝒀 _ {1} \mid 𝒀 _ {2} \sim \chi _ {n-m+1}^{2}$ (as in `Theorem 5.7`), whose law does not depend on $𝒀 _ {2}$ and is therefore unconditional by `Theorem 2.1`.

**Note.** The proof follows immediately after the box via orthogonal invariance, partitioned inverse (Schur complement), and conditioning on the last m - 1 columns of Y. Section 11.17 Multivariate Normal. Source passage: Ch_11/Ch_11.md, lines 1115-1115; proof lines 1117-1132; manuscript p. 329.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L6340-L6664)
