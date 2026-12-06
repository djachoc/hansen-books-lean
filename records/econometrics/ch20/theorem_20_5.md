[Econometrics: records](../README.md) / [`ch20`](README.md)

### Theorem 20.5

**Depends on:** Definition (20.10 sample and standardized design matrices), Assumption 20.1, Theorem 20.4, Definition (20.10 spectral norm)

**Regime.** n, K -> infinity; inherited: Assumption 20.1 (and i.i.d. sampling via Theorem 20.4)

**Delivers.** spectral-norm consistency of the inverse standardized design matrix &#124;&#124;Q_tilde_K^{-1} - I_K&#124;&#124; ->\_p 0 and eigenvalue convergence lambda_max(Q_tilde_K^{-1}) = 1 / lambda_min(Q_tilde_K) ->\_p 1

**Statement.**
**Theorem 20.5** If Assumption 20.1 holds then

$$
    \left\Vert\widetilde{𝑸} _ {K}^{-1}-𝑰 _ {K}\right\Vert \xrightarrow{p} 0 \qquad (20.20)
$$

and

$$
    \lambda _ {\max }\left(\widetilde{𝑸} _ {K}^{-1}\right)=1 / \lambda _ {\min }\left(\widetilde{𝑸} _ {K}\right) \xrightarrow{p} 1 . \qquad (20.21)
$$

**Proof.**
By the spectral decomposition we can write $\widetilde{𝑸} _ {K}=𝑯^{\prime} \Lambda 𝑯$ where $𝑯^{\prime} 𝑯=𝑰 _ {K}$ and $\Lambda=\mathop{\mathrm{diag}}\nolimits\left(\lambda _ {1}, \ldots, \lambda _ {K}\right)$ are the eigenvalues. Then

$$
    \left\Vert\widetilde{𝑸} _ {K}-𝑰 _ {K}\right\Vert=\left\Vert 𝑯^{\prime}\left(\Lambda-𝑰 _ {K}\right) 𝑯\right\Vert=\left\Vert\Lambda-𝑰 _ {K}\right\Vert=\max _ {j \leq K}\left\vert\lambda _ {j}-1\right\vert \xrightarrow[p]{ } 0
$$

by Theorem 20.4. This implies $\min _ {j \leq K}\left\vert\lambda _ {j}\right\vert \xrightarrow[p]{ } 1$ which is (20.21). Similarly

$$
    \begin{aligned}
    \left\Vert\widetilde{𝑸} _ {K}^{-1}-𝑰 _ {K}\right\Vert & =\left\Vert 𝑯^{\prime}\left(\Lambda^{-1}-𝑰 _ {K}\right) 𝑯\right\Vert \cr
    & =\left\Vert\Lambda^{-1}-𝑰 _ {K}\right\Vert \cr
    & =\max _ {j \leq K}\left\vert\lambda _ {j}^{-1}-1\right\vert \cr
    & \leq \frac{\max _ {j \leq K}\left\vert1-\lambda _ {j}\right\vert}{\min _ {j \leq K}\left\vert\lambda _ {j}\right\vert} \underset{p}{\longrightarrow} 0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Because $\widetilde{𝑸} _ {K} \ge 0$ can be singular in finite samples (whenever $K \gt n$ or sample points tie), $\widetilde{𝑸} _ {K}^{-1}$ is interpreted via the Moore-Penrose pseudoinverse $\widetilde{𝑸} _ {K}^{-}$ on the vanishing complement of the good event $E _ {n} := \lbrace\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert \le 1/2\rbrace$, which satisfies $ℙ(E _ {n}) \to 1$ by `Theorem 20.4`. On $E _ {n}$, Weyl's eigenvalue perturbation inequality (Horn and Johnson (2012, Theorem 4.3.1)) ensures every eigenvalue $\lambda _ {j}$ of symmetric $\widetilde{𝑸} _ {K}$ satisfies $\lambda _ {j} \ge 1 - \max _ {1 \le m \le K}\vert\lambda _ {m} - 1\vert = 1 - \Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert \ge 1/2 \gt 0$; strict positivity $\lambda _ {j} \gt 0$ is what licenses both $\widetilde{𝑸} _ {K} \gt 0$ (invertibility w.p.a. 1) and the proof's identification $\min _ {j}\vert\lambda _ {j}\vert = \lambda _ {\min}(\widetilde{𝑸} _ {K})$ and $\Vert\widetilde{𝑸} _ {K}^{-1}\Vert = \max _ {j}\vert\lambda _ {j}^{-1}\vert = (\lambda _ {\min}(\widetilde{𝑸} _ {K}))^{-1} \le 2$, yielding $\Vert\widetilde{𝑸} _ {K}^{-1} - 𝑰 _ {K}\Vert = \Vert\widetilde{𝑸} _ {K}^{-1}(𝑰 _ {K} - \widetilde{𝑸} _ {K})\Vert \le \Vert\widetilde{𝑸} _ {K}^{-1}\Vert\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert \le 2\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert = O _ {p}(\zeta _ {K}\sqrt{\log(K)/n}) = o _ {p}(1)$ on $E _ {n}$. Furthermore, by Ostrowski's congruence theorem (Horn and Johnson (2012, Theorem 4.5.9)) and Part 1 of `Assumption 20.1`, $\lambda _ {\min}(\widehat{𝑸} _ {K}) = \lambda _ {\min}(𝑸 _ {K}^{1/2}\widetilde{𝑸} _ {K}𝑸 _ {K}^{1/2}) \ge \lambda _ {\min}(𝑸 _ {K})\lambda _ {\min}(\widetilde{𝑸} _ {K}) \ge \underline{\lambda}/2 \gt 0$ on $E _ {n}$, proving $𝑿 _ {K}^{\prime}𝑿 _ {K} = n\widehat{𝑸} _ {K}$ is invertible w.p.a. 1.

**Note.** Section 20.10 Matrix Convergence. Source passage: Ch_20/Ch_20.md, lines 453-463; proof lines 1126-1143; manuscript p. 720.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesGramConcentration.lean#L252-L262)
