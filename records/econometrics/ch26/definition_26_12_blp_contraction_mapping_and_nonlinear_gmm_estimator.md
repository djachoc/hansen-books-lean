[Econometrics: records](../README.md) / [`ch26`](README.md)

### Definition (26.12 BLP contraction mapping and nonlinear GMM estimator)

**Depends on:** Definition (26.12 BLP demand model and market share)

**Statement.**
Berry, Levinsohn, and Pakes (1995) show that the solution can be obtained by iterating on

$$
    \delta _ {j}^{i}=\delta _ {j}^{i-1}+\log S _ {j}-\log \widetilde{P} _ {j}\left(\delta^{i-1}, \alpha\right) . \qquad (26.26)
$$

The solution is an implicit set of $J$ equations $\delta _ {j}=\delta _ {j}(S, \alpha)$.

We combine $\delta _ {j}=\delta _ {j}(S, \alpha)$ with (26.23) to obtain the regression-like expression $\delta _ {j}(S, \alpha)=X _ {j}^{\prime} \gamma+\xi _ {j}$. Combined with (26.22) we obtain the moment equations

$$
    𝔼\left[Z _ {j}\left(\delta _ {j}(S, \alpha)-X _ {j}^{\prime} \gamma\right)\right]=0
$$

for $j=1, \ldots, J$.

Estimation is by nonlinear GMM. The observations are markets indexed $t=1, \ldots, T$, including quantities $Q _ {j t}$, prices and characteristics $X _ {j t}$, and instruments $Z _ {j t}$. Market shares are $S _ {j t}=Q _ {j t} / M _ {t}$, where $M _ {t}$ is the number of individuals in the market. Let $S _ {t}=\left(S _ {1 t}, \ldots, S _ {J t}\right)$. The moment equation is

$$
    \bar{g}(\gamma, \alpha)=\frac{1}{T J} \sum _ {t=1}^{T} \sum _ {j=1}^{J} Z _ {j t}\left(\delta _ {j t}\left(S _ {t}, \alpha\right)-X _ {j t}^{\prime} \gamma\right) .
$$

The GMM estimator $(\widehat{\gamma}, \widehat{\alpha})$ minimizes the criterion $\bar{g}(\gamma, \alpha)^{\prime} 𝑾 \bar{g}(\gamma, \alpha)$ for a weight matrix $𝑾$.

We mentioned earlier that observations may include demographic information. This can be incorporated as follows. We can add individual characteristics (e.g. income) to the utility model (26.21) as interactions with the product characteristics $X _ {j}$. Since individual characteristics are unobserved they can be treated as random but with a known distribution (taken from the known market-level demographic data). For example, Berry, Levinsohn, and Pakes (1995) treat individual income as log-normally distributed. These random variables are then treated jointly with the random coefficients with no effective change in the estimation method.

An asymptotic theory developed by Berry, Linton, and Pakes (2004) shows that this GMM estimator is consistent and asymptotically normal as $J \rightarrow \infty$ under certain assumptions. This means that the estimator can be applied in contexts with small $T$ and large $J$, as well as in contexts with large $T$.

**Referenced equations:**

$$
    U _ {j}^{\ast}=X _ {j}^{\prime} \eta+\xi _ {j}+\varepsilon _ {j} \qquad (26.21)
$$

$$
    𝔼\left[Z _ {j} \xi _ {j}\right]=0 . \qquad (26.22)
$$

$$
    \delta _ {j}=X _ {j}^{\prime} \gamma+\xi _ {j} . \qquad (26.23)
$$

$$
    S _ {j}=\widetilde{P} _ {j}(\delta, \alpha) \qquad (26.25)
$$

**Note (addendum).** Mathematical completion (proof of BLP contraction (26.26) and $\text{large-}J$ GMM regularity): (1) *Contraction mapping proof (Berry, Levinsohn, and Pakes (1995, Appendix I))*: With the outside-good denominator restored ($s _ {jg}(\delta) = \frac{\exp(\delta _ {j} + X _ {j}'V _ {g})}{1 + \sum _ {m=1}^{J}\exp(\delta _ {m} + X _ {m}'V _ {g})}$, $s _ {0g}(\delta) = 1 - \sum _ {m=1}^{J} s _ {mg}(\delta) \gt 0$) and $S _ {0}, S _ {1}, \dots, S _ {J} \gt 0$, define $T _ {j}(\delta) := \delta _ {j} + \log S _ {j} - \log\widetilde{P} _ {j}(\delta, \alpha)$ ($j = 1, \dots, J$). Differentiating gives strictly positive Jacobian entries $\frac{\partial T _ {j}}{\partial\delta _ {j}} = 1 - \frac{1}{\widetilde{P} _ {j}}\frac{1}{G}\sum _ {g=1}^{G} s _ {jg}(1 - s _ {jg}) = \frac{\frac{1}{G}\sum _ {g=1}^{G} s _ {jg}^{2}}{\widetilde{P} _ {j}} \gt 0$ and $\frac{\partial T _ {j}}{\partial\delta _ {\ell}} = \frac{\frac{1}{G}\sum _ {g=1}^{G} s _ {jg}s _ {\ell g}}{\widetilde{P} _ {j}} \gt 0$ ($\ell \ne j$), whose $\ell _ {\infty}$ row sum satisfies $\sum _ {\ell=1}^{J}\bigl\vert\frac{\partial T _ {j}}{\partial\delta _ {\ell}}\bigr\vert = \frac{\frac{1}{G}\sum _ {g=1}^{G} s _ {jg}(1 - s _ {0g})}{\widetilde{P} _ {j}} = 1 - \frac{\frac{1}{G}\sum _ {g=1}^{G} s _ {jg}s _ {0g}}{\widetilde{P} _ {j}} \lt 1$. Because $T$ is monotone and maps a compact invariant box $[\underline{\delta}, \overline{\delta}] \subset ℝ^{J}$ into itself on which $\sup _ {\delta \in [\underline{\delta}, \overline{\delta}]}\Vert DT(\delta)\Vert _ {\infty} \le \kappa \lt 1$, the Banach Contraction Mapping Theorem guarantees a unique fixed point $\delta(S, \alpha)$ and geometric convergence $\Vert\delta^{i} - \delta(S, \alpha)\Vert _ {\infty} \le \kappa^{i}\Vert\delta^{0} - \delta(S, \alpha)\Vert _ {\infty}$ (when $V \equiv 0$, $\delta _ {j}(S) = \log(S _ {j}/S _ {0})$ in closed form, Berry (1994)). (2) *GMM identification and large-*$J$ *asymptotics*: Point identification of $(\gamma, \alpha) \in ℝ^{k _ {X}+k _ {\alpha}}$ requires $\dim(Z _ {jt}) \ge k _ {X} + k _ {\alpha}$, $𝑾 \gt 0$ (or nonsingular on the Jacobian range), and full column rank of $𝔼\bigl[Z _ {jt}\bigl(\frac{\partial\delta _ {jt}(S _ {t}, \alpha _ {0})}{\partial\alpha'},\thinspace -X _ {jt}'\bigr)\bigr]$ (for fixed $\alpha$, $\widehat{\gamma}(\alpha)$ concentrates out via linear 2SLS/GMM). In the $J \to \infty$ ($\text{fixed-}T$) regime of Berry, Linton, and Pakes (2004, Theorem 2), consistency and $\sqrt{J}$-asymptotic normality require consumer market size $M _ {t}$ and simulation draws $G$ to satisfy $J^{2}/M _ {t} \to 0$ and $J^{2}/G \to 0$ so share-sampling and simulation nonlinearities in $\delta _ {jt}(S _ {t}, \alpha)$ are $o _ {p}(J^{-1/2})$.

**Note.** Section 26.12 BLP Demand Model. Source passage: Ch_26/Ch_26.md, lines 668-694; manuscript p. 848-849.

**Note (references).** (1) Berry, Steven (1994): “Estimating discrete choice models of product differentiation,” *RAND Journal of Economics*, 25, 242-262. · [DOI 10.2307/2555829](https://doi.org/10.2307/2555829) (2) Berry, Steven, James Levinsohn, and Ariel Pakes (1995): “Automobile prices in market equilibrium,” *Econometrica*, 63, 841-890. · [DOI 10.2307/2171802](https://doi.org/10.2307/2171802) (3) Berry, Steven, Oliver Linton, and Ariel Pakes (2004): “Limit theorems for estimating the parameters of differentiated product demand systems,” *Review of Economic Studies*, 71, 613-654. · [DOI 10.1111/j.1467-937x.2004.00298.x](https://doi.org/10.1111/j.1467-937x.2004.00298.x)
