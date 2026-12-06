[Econometrics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.4

**Depends on:** Definition (9.12 minimum distance statistic), Assumption 7.2, Assumption 7.3, Assumption 7.4, Theorem 8.10

**Regime.** i.i.d. regression, finite fourth moments, positive definite regressor second moment, differentiable full-rank restriction and positive definite contrast covariance under the null; inherited: Assumptions 7.2, 7.3, 7.4

**Delivers.** Chi-square null limit with q degrees of freedom for the efficient minimum distance statistic.

**Statement.**
**Theorem 9.4** Under Assumptions 7.2, 7.3, 7.4, and $ℍ _ {0}: \theta=\theta _ {0} \in ℝ^{q}, J^{\ast} \xrightarrow[d]{ } \chi _ {q}^{2}$.

**Referenced equations:**

$$
    \widetilde{\beta}-\beta=\left(𝑰 _ {k}-\widehat{𝑾}^{-1} \widehat{𝑹}\left(𝑹 _ {n}^{\ast \prime} \widehat{𝑾}^{-1} \widehat{𝑹}\right)^{-1} 𝑹 _ {n}^{\ast \prime}\right)(\widehat{\beta}-\beta) . \qquad (8.54)
$$

**Proof.**
We now demonstrate Theorem 9.4. The conditions of Theorem 8.10 hold, because $ℍ _ {0}$ implies Assumption 8.1. From (8.54) with $\widehat{𝑾}=\widehat{𝑽} _ {\beta}$, we see that

$$
    \begin{aligned}
    \sqrt{n}\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}\right) & =\widehat{𝑽} _ {\beta} \widehat{𝑹}\left(𝑹 _ {n}^{\ast \prime} \widehat{𝑽} _ {\beta} \widehat{𝑹}\right)^{-1} 𝑹 _ {n}^{\ast \prime} \sqrt{n}(\widehat{\beta}-\beta) \cr
    & \underset{d}{\longrightarrow} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} \mathrm{N}\left(0, 𝑽 _ {\beta}\right)=𝑽 _ {\beta} 𝑹 Z
    \end{aligned}
$$

where $Z \sim \mathrm{\nobreakspace N}\left(0,\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1}\right)$. Thus

$$
    J^{\ast}=n\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{\prime} \widehat{𝑽} _ {\beta}^{-1}\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}\right) \underset{d}{\longrightarrow} Z^{\prime} 𝑹^{\prime} 𝑽 _ {\beta} 𝑽 _ {\beta}^{-1} 𝑽 _ {\beta} 𝑹 Z=Z^{\prime}\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right) Z=\chi _ {q}^{2}
$$

as claimed.

**Note (printed slip).** The demonstration says the conditions of Theorem 8.10 hold “because ℍ₀ implies Assumption 8.1”; Theorem 8.10 is stated under Assumptions 7.2, 8.2 and 8.3, and for the nonlinear null used here the relevant condition is Assumption 8.3 (Assumption 8.1 is the linear restriction R′β = c).

**Note (printed slip).** The demonstration says “From (8.54) with Ŵ = V̂β”; read Ŵ = V̂β⁻¹, the efficient weight used to define (9.10), which is what turns (8.54) into the displayed expression.

**Note (addendum).** Mathematical completion (omitted full-rank condition $𝑽 _ {\beta} \gt 0$, self-contained consistency proof, and asymptotic equivalence $J^{\ast} = W + o _ {p}(1){}$): (1) *Strengthened nonsingularity* $𝑽 _ {\beta} \gt 0$ (${\Omega \gt 0}$): `Assumption 7.4` ($𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$) only guarantees nonsingularity of the $q \times q$ contrast covariance, whereas defining $J^{\ast}$ in (9.10) and applying `Theorem 8.10` with $\widehat{𝑾} = \widehat{𝑽} _ {\beta}^{-1} \xrightarrow{p} 𝑽 _ {\beta}^{-1} \gt 0$ (`Assumption 8.2`) require **full $k \times k$ positive definiteness $𝑽 _ {\beta} \gt 0$** (equivalently $\Omega = 𝔼[XX^{\prime}e^{2}] \gt 0$), $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$, and $r$ continuous on $ℝ^{k}$ and $C^{1}$ on a neighborhood $U$ of $\beta _ {0}$ (`Assumption 8.3` applied to $r(\beta) - \theta _ {0}$). Counterexample when `Assumption 7.2`–`Assumption 7.4` hold but $𝑽 _ {\beta}$ is singular: let $X _ {i} \in \lbrace(1, 0)^{\prime}, (0, 1)^{\prime}\rbrace$ with probability ${1}/2$ each ($𝑸 _ {XX} = \frac{1}{2}𝑰 _ {2} \gt 0$), $e _ {i} = \mathbb{1}\lbrace X _ {i} = (1, 0)^{\prime}\rbrace\varepsilon _ {i}$ with $\varepsilon _ {i} \sim \mathrm{N}(0, 1)$ independent of $X _ {i}$, and $\theta = \beta _ {1}$ ($𝑹 = (1, 0)^{\prime}$); then $V _ {\theta} = 2 \gt 0$ satisfies `Assumption 7.4`, yet $\widehat{e} _ {i} = 0$ identically whenever $X _ {i} = (0, 1)^{\prime}$, so $\widehat{𝑽} _ {\beta} = \mathop{\mathrm{diag}}\nolimits(\widehat{v} _ {11}, 0)$ is singular in every sample and $J^{\ast}$ in (9.10) is undefined. (2) *Self-contained proof of consistency and* $\chi _ {q}^{2}$ *limit*: Set $\lambda _ {0} := \lambda _ {\min}(𝑽 _ {\beta}^{-1}) \gt 0$ and $\Lambda _ {0} := \lambda _ {\max}(𝑽 _ {\beta}^{-1}) \lt \infty$. On the event $E _ {n} := \lbrace\frac{1}{2}\lambda _ {0}𝑰 _ {k} \le \widehat{𝑽} _ {\beta}^{-1} \le 2\Lambda _ {0}𝑰 _ {k}\rbrace$ ($ℙ[E _ {n}] \to 1$), feasibility of $\beta _ {0} \in B _ {0}$ ($r(\beta _ {0}) = \theta _ {0}$) gives $\frac{n}{2}\lambda _ {0}\Vert\widetilde{\beta} _ {\mathrm{emd}} - \widehat{\beta}\Vert^{2} \le J(\widetilde{\beta} _ {\mathrm{emd}}) \le J(\beta _ {0}) \le 2n\Lambda _ {0}\Vert\widehat{\beta} - \beta _ {0}\Vert^{2}$; since $\Vert\widehat{\beta} - \beta _ {0}\Vert = O _ {p}(n^{-1/2})$ (`Theorem 7.3`), $\Vert\widetilde{\beta} _ {\mathrm{emd}} - \beta _ {0}\Vert \le (1 + 2\sqrt{\Lambda _ {0}/\lambda _ {0}})\Vert\widehat{\beta} - \beta _ {0}\Vert = O _ {p}(n^{-1/2}) \xrightarrow{p} 0$, supplying the consistency assumed in `Theorem 8.10`. On $\lbrace\widetilde{\beta} _ {\mathrm{emd}} \in U,\thinspace \widehat{𝑽} _ {\beta} \gt 0\rbrace$ (probability ${1} - o(1){}$), Lagrange's theorem (Magnus and Neudecker (2019, Theorem 7.10)) and row-wise MVT $0 = r(\widetilde{\beta} _ {\mathrm{emd}}) - \theta _ {0} = 𝑹 _ {n}^{\ast\prime}(\widetilde{\beta} _ {\mathrm{emd}} - \beta _ {0})$ yield (8.54) with $\widehat{𝑾} = \widehat{𝑽} _ {\beta}^{-1}$ and $\widehat{𝑹} _ {\mathrm{md}} := \frac{\partial}{\partial\beta}r(\widetilde{\beta} _ {\mathrm{emd}})^{\prime} \xrightarrow{p} 𝑹$ ($𝑹 _ {n}^{\ast} \xrightarrow{p} 𝑹$), so $\sqrt{n}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{emd}}) = \widehat{𝑽} _ {\beta}\widehat{𝑹} _ {\mathrm{md}}(𝑹 _ {n}^{\ast\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} _ {\mathrm{md}})^{-1}𝑹 _ {n}^{\ast\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0}) = 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0}) + o _ {p}(1)$. Substituting into (9.10) and applying `Theorem 6.7` and item 5 of `Theorem 5.3` gives $J^{\ast} = [𝑹^{\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0})]^{\prime}(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}[𝑹^{\prime}\sqrt{n}(\widehat{\beta} - \beta _ {0})] + o _ {p}(1) = W + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}$ (Newey and McFadden (1994, Theorem 9.2)).

**Note.** The derivation follows the paragraph on implementing the test and ends with “as claimed.” Section 9.12 Minimum Distance Tests. Source passage: Ch_09/Ch_09.md, lines 395-395; proof lines 399-414; manuscript p. 233.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L2036-L2065)
