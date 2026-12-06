[Econometrics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.10

**Depends on:** Definition (8.14 nonlinearly constrained estimators), Assumption 8.2, Assumption 8.3, Theorem 8.8, Definition (8.14 estimated covariance under nonlinear constraints), Assumption 7.2, Theorem 7.3, Theorem 7.6

**Regime.** i.i.d., finite fourth moments, positive definite regressor second moment, convergent positive definite weight, correct continuously differentiable restriction and full-rank derivative. Inherited: Assumptions 7.2, 8.2 and 8.3.

**Delivers.** Asymptotic normality of restricted MD and CLS with nonlinear equalities and the minimum asymptotic covariance at the efficient weight.

**Statement.**
**Theorem 8.10** Under Assumptions 7.2, 8.2, and 8.3, for $\widetilde{\beta}=\widetilde{\beta} _ {\mathrm{md}}$ and $\widetilde{\beta}=\widetilde{\beta} _ {\text {cls }}$ defined in (8.45) and (8.46),

$$
    \sqrt{n}(\widetilde{\beta}-\beta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}(𝑾)\right)
$$

as $n \rightarrow \infty$ where $𝑽 _ {\beta}(𝑾)$ is defined in (8.24). For $\widetilde{\beta} _ {\mathrm{cls}}, 𝑾=𝑸 _ {X X}$ and $𝑽 _ {\beta}(𝑾)=𝑽 _ {\text {cls }}$ as defined in Theorem 8.8. $𝑽 _ {\beta}(𝑾)$ is minimized with $𝑾=𝑽 _ {\beta}^{-1}$ in which case the asymptotic variance is

$$
    𝑽 _ {\beta}^{\ast}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} .
$$

**Referenced equations:**

$$
    \begin{aligned}
    & \widetilde{\beta} _ {\mathrm{cls}}=\underset{r(\beta)=0}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta)  \qquad (8.45)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \widetilde{\beta} _ {\mathrm{md}}=\underset{r(\beta)=0}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) \qquad (8.46)
    \end{aligned}
$$

$$
    \begin{gathered}
    𝑽 _ {\beta}(𝑾)=𝑽 _ {\beta}-𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} \cr
    -𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑾^{-1} \cr
    +𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑾^{-1} \qquad (8.24)
    \end{gathered}
$$

$$
    ℒ(\beta, \lambda)=\frac{1}{2} J(\beta)+\lambda^{\prime} r(\beta) \qquad (8.47)
$$

$$
    \widehat{𝑹}=\frac{\partial}{\partial \beta} r\left(\widetilde{\beta} _ {\mathrm{md}}\right)^{\prime} . \qquad (8.48)
$$

**Proof.**
We show the result for the minimum distance estimator $\widetilde{\beta}=\widetilde{\beta} _ {\mathrm{md}}$ as the proof for the constrained least squares estimator is similar. For simplicity we assume that the constrained estimator is consistent $\widetilde{\beta} \xrightarrow[p]{ } \beta$. This can be shown with more effort, but requires a deeper treatment than appropriate for this textbook.

For each element $r _ {j}(\beta)$ of the $q$-vector $r(\beta)$, by the mean value theorem there exists a $\beta _ {j}^{\ast}$ on the line segment joining $\widetilde{\beta}$ and $\beta$ such that

$$
    r _ {j}(\widetilde{\beta})=r _ {j}(\beta)+\frac{\partial}{\partial \beta} r _ {j}\left(\beta _ {j}^{\ast}\right)^{\prime}(\widetilde{\beta}-\beta) . \qquad (8.52)
$$

Let $𝑹 _ {n}^{\ast}$ be the $k \times q$ matrix

$$
    𝑹^{\ast}=\left[\begin{array}{cccc}
    \frac{\partial}{\partial \beta} r _ {1}\left(\beta _ {1}^{\ast}\right) & \frac{\partial}{\partial \beta} r _ {2}\left(\beta _ {2}^{\ast}\right) & \cdots & \frac{\partial}{\partial \beta} r _ {q}\left(\beta _ {q}^{\ast}\right)
    \end{array}\right] .
$$

Since $\widetilde{\beta} \xrightarrow[p]{ } \beta$ it follows that $\beta _ {j}^{\ast} \xrightarrow[p]{ } \beta$, and by the CMT, $𝑹^{\ast} \xrightarrow[p]{ } 𝑹$. Stacking the (8.52), we obtain

$$
    r(\widetilde{\beta})=r(\beta)+𝑹^{\ast \prime}(\widetilde{\beta}-\beta) .
$$

Since $r(\widetilde{\beta})=0$ by construction and $r(\beta)=0$ by Assumption 8.1 this implies

$$
    0=𝑹^{\ast \prime}(\widetilde{\beta}-\beta) . \qquad (8.53)
$$

The first-order condition for (8.47) is $\widehat{𝑾}(\widehat{\beta}-\widetilde{\beta})=\widehat{𝑹} \widetilde{\lambda}$ where $\widehat{𝑹}$ is defined in (8.48). Premultiplying by $𝑹^{\ast \prime} \widehat{𝑾}^{-1}$, inverting, and using (8.53), we find

$$
    \widetilde{\lambda}=\left(𝑹^{\ast \prime} \widehat{𝑾}^{-1} \widehat{𝑹}\right)^{-1} 𝑹^{\ast \prime}(\widehat{\beta}-\widetilde{\beta})=\left(𝑹^{\ast \prime} \widehat{𝑾}^{-1} \widehat{𝑹}\right)^{-1} 𝑹^{\ast \prime}(\widehat{\beta}-\beta) .
$$

Thus

$$
    \widetilde{\beta}-\beta=\left(𝑰 _ {k}-\widehat{𝑾}^{-1} \widehat{𝑹}\left(𝑹 _ {n}^{\ast \prime} \widehat{𝑾}^{-1} \widehat{𝑹}\right)^{-1} 𝑹 _ {n}^{\ast \prime}\right)(\widehat{\beta}-\beta) . \qquad (8.54)
$$

From Theorem 7.3 and Theorem 7.6 we find

$$
    \begin{aligned}
    \sqrt{n}(\widetilde{\beta}-\beta) & =\left(𝑰 _ {k}-\widehat{𝑾}^{-1} \widehat{𝑹}\left(𝑹 _ {n}^{\ast \prime} \widehat{𝑾}^{-1} \widetilde{𝑹}\right)^{-1} 𝑹 _ {n}^{\ast \prime}\right) \sqrt{n}(\widehat{\beta}-\beta) \cr
    & \underset{d}{\longrightarrow}\left(𝑰 _ {k}-𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \mathrm{N}\left(0, 𝑽 _ {\beta}\right) \cr
    & =\mathrm{N}\left(0, 𝑽 _ {\beta}(𝑾)\right) .
    \end{aligned}
$$

**Note (printed slip).** The proof introduces the starred gradient matrix with a subscript n and then alternates between the forms with and without it.

**Note (printed slip).** Before (8.53) the proof cites Assumption 8.1 for the zero nonlinear restriction. Assumption 8.3, part 1, states it.

**Note (printed slip).** The final expansion prints a tilde over the last gradient inside the inverse. Equation (8.54) prints a hat.

**Note (addendum).** Mathematical completion (omitted proof of consistency $\widetilde{\beta} \xrightarrow{p} \beta$ and completion of KKT/MVT steps): Assume `Assumption 7.2`, `Assumption 8.2`, and `Assumption 8.3` (with $r \in C^{1}(B(\beta, \delta _ {0}))$; continuity of $r$ on $ℝ^{k}$, which makes $B := \lbrace b \in ℝ^{k} : r(b) = 0\rbrace$ closed, matters only for the existence of $\widetilde{\beta}$ and is not used below; for the efficient weight $𝑾 = 𝑽 _ {\beta}^{-1}$ via `Theorem 7.6`, additionally assume ${\Omega \gt 0}$). (1) *Self-contained proof of consistency and* $\sqrt{n}$*-tightness without compactness*: By `Result (8.5 CLS as minimum distance)`, $\widetilde{\beta} _ {\mathrm{cls}}$ is the special case $\widetilde{\beta} _ {\mathrm{md}}$ with $\widehat{𝑾} = \widehat{𝑸} _ {XX} \xrightarrow{p} 𝑸 _ {XX} \gt 0$ (`Theorem 7.1`), so both estimators minimize $n^{-1}J(b) = (\widehat{\beta} - b)^{\prime}\widehat{𝑾}(\widehat{\beta} - b)$ over $b \in B$. Set $\lambda _ {0} := \lambda _ {\min}(𝑾) \gt 0$, $\Lambda _ {0} := \lambda _ {\max}(𝑾) \lt \infty$, and $\kappa := \Lambda _ {0}/\lambda _ {0} \ge 1$. On the event $E _ {n} := \lbrace\frac{1}{2}\lambda _ {0}𝑰 _ {k} \le \widehat{𝑾} \le 2\Lambda _ {0}𝑰 _ {k}\rbrace$ (which satisfies $ℙ(E _ {n}) \to 1$ by `Assumption 8.2`), feasibility of the true $\beta \in B$ ($r(\beta) = 0$) gives $\frac{1}{2}\lambda _ {0}\Vert\widetilde{\beta} - \widehat{\beta}\Vert^{2} \le (\widetilde{\beta} - \widehat{\beta})^{\prime}\widehat{𝑾}(\widetilde{\beta} - \widehat{\beta}) \le (\beta - \widehat{\beta})^{\prime}\widehat{𝑾}(\beta - \widehat{\beta}) \le 2\Lambda _ {0}\Vert\widehat{\beta} - \beta\Vert^{2}$, whence $\Vert\widetilde{\beta} - \beta\Vert \le \Vert\widetilde{\beta} - \widehat{\beta}\Vert + \Vert\widehat{\beta} - \beta\Vert \le (1 + 2\sqrt{\kappa})\Vert\widehat{\beta} - \beta\Vert$. Since $\Vert\widehat{\beta} - \beta\Vert = O _ {p}(n^{-1/2}) = o _ {p}(1)$ by `Theorem 7.3`, this immediately establishes both $\widetilde{\beta} \xrightarrow{p} \beta$ and $\widetilde{\beta} - \beta = O _ {p}(n^{-1/2})$! (2) *Justification of Lagrange FOC and matrix inversion*: Shrinking $\delta _ {1} \in (0, \delta _ {0}]$ so $\mathop{\mathrm{rank}}\nolimits(𝑹(b)) = q$ for all $b \in B(\beta, \delta _ {1})$, consistency implies $ℙ(\widetilde{\beta} \in B(\beta, \delta _ {1}),\thinspace \widehat{𝑾} \gt 0) \to 1$. On this event, LICQ holds at $\widetilde{\beta}$, so Lagrange's Theorem (Magnus and Neudecker (2019, Theorem 7.10)) yields a unique multiplier $\lambda _ {\mathrm{L}} \in ℝ^{q}$ solving $-n\widehat{𝑾}(\widehat{\beta} - \widetilde{\beta}) + \widehat{𝑹}\lambda _ {\mathrm{L}} = 0$, matching the proof's FOC with $\widetilde{\lambda} := n^{-1}\lambda _ {\mathrm{L}}$. Furthermore, because each segment point $\beta _ {j}^{\ast}$ in (8.52) satisfies $\Vert\beta _ {j}^{\ast} - \beta\Vert \le \Vert\widetilde{\beta} - \beta\Vert \xrightarrow{p} 0$, `Theorem 6.6` gives $𝑹 _ {n}^{\ast} \xrightarrow{p} 𝑹$ and $\widehat{𝑹} \xrightarrow{p} 𝑹$, so the (generally asymmetric) $q \times q$ matrix $𝑹 _ {n}^{\ast\prime}\widehat{𝑾}^{-1}\widehat{𝑹} \xrightarrow{p} 𝑹^{\prime}𝑾^{-1}𝑹 \gt 0$ is nonsingular w.p.a. 1 ($ℙ(\det(𝑹 _ {n}^{\ast\prime}\widehat{𝑾}^{-1}\widehat{𝑹}) \ne 0) \to 1$), justifying (8.54), and Slutsky's theorem (`Theorem 6.7`) with `Theorem 8.9` yields the Gaussian limit and optimality of $𝑾 = 𝑽 _ {\beta}^{-1}$.

**Note.** Section 8.16 gives the MD argument conditional on consistency of the constrained estimator and says the CLS proof is similar. The covariance function comes from Theorem 8.7, equation (8.24). Section 8.14 Nonlinear Constraints. Source passage: Ch_08/Ch_08.md, lines 972-982; proof lines 1072-1122; manuscript p. 216.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L3420-L3494). Also: [`theorem_8_10_eventually`](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L3334-L3418), [`theorem_8_10`](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L3026-L3303)
