[Econometrics: records](../README.md) / [`ch26`](README.md)

### Definition (26.12 BLP demand model and market share)

**Depends on:** Definition (26.7 mixed logit model and log-likelihood), Definition (26.7 Monte Carlo integration for mixed logit)

**Statement.**
A major development in the 1990s was the extension of conditional logit to models of aggregate market demand. Many of the ideas were developed in the seminal papers of Berry (1994) and Berry, Levinsohn, and Pakes (1995). For a review see Ackerberg, Benkard, Berry, and Pakes (2007). This model - widely known as the **BLP model** - has become popular in applied industrial organization. To discuss implementation we use as examples the applications in Berry, Levinsohn, and Pakes (1995) and Nevo (2001).

The context is market-level observations. A "market" is typically a time period matched with a location. For example, a market in Berry, Levinsohn, and Pakes (1995) is the United States for one calendar year. A market in Nevo (2001) is one of 65 U.S. cities for one quarter of a year. An observation contains a set of $J$ goods. In Berry, Levinsohn, and Pakes (1995) the goods are 997 distinct automobile models. In Nevo (2001) the goods are 25 ready-to-eat breakfast cereals. Observations typically include the price and sale quantities of each good, a set of characteristics of each good, and possibly information on demographic characteristics of the market population.

The model is derived from a conditional logit specification of individual behavior. The standard assumption is that each individual in the market purchases one of the $J$ goods or makes no purchase (the latter is called the outside alternative). This requires taking a stand on the number of individuals in the market. For example, in Berry, Levinsohn, and Pakes (1995) the number of individuals is the entire U.S. population. Their assumption is that each individual makes at most one automobile purchase during each calendar year. In Nevo (2001) the population is the number of individuals in each city. He assumes that each individual purchases a one-quarter (91-day) supply of one brand of breakfast cereal, or purchases no breakfast cereal (the outside alternative). By explicitly including the outside option as a choice these authors model aggregate demand. Alternatively, they could have excluded the outside option and examined choice among the $J$ goods. This would have modelled market shares (percentages of total purchases) but not aggregate demand. The trade-off is the need to take a stand on the number of individuals in the market.

The model is that each individual purchases one of a set of $J$ goods indexed $j=1, \ldots, J$ or an unobserved outside good. The utility from good $j$ takes a mixed logit form:

$$
    U _ {j}^{\ast}=X _ {j}^{\prime} \eta+\xi _ {j}+\varepsilon _ {j} \qquad (26.21)
$$

where $X _ {j}$ includes the price and characteristics of good $j$. The coefficient $\eta$ is random (specific to an individual) as in the mixed logit model. The variables $\xi _ {j}$ and $\varepsilon _ {j}$ are unobserved errors. $\xi _ {j}$ is market-level and $\varepsilon _ {j}$ is specific to the individual.

The market error $\xi _ {j}$ may contain unobserved product characteristics so is likely correlated with product price. Identification requires a vector of instruments $Z _ {j}$ which satisfy

$$
    𝔼\left[Z _ {j} \xi _ {j}\right]=0 . \qquad (26.22)
$$

Berry, Levinsohn, and Pakes (1995) recommend as instruments the non-price characteristics in $X _ {j}$, the sum of characteristics of goods sold by the same firm, and the sum of characteristics of goods sold by other firms. Nevo (2001) also includes the prices of goods in other markets, which is valid if demand shocks are uncorrelated across markets. There is considerable attention in the literature given to the choice and construction of instruments.

Write $\gamma=𝔼[\eta], V=\eta-\gamma$, and assume that $V$ has distribution $F(V \mid \alpha)$ with parameters $\alpha$ (typically $\mathrm{N}(0, \Sigma))$. Set

$$
    \delta _ {j}=X _ {j}^{\prime} \gamma+\xi _ {j} . \qquad (26.23)
$$

Since the model is mixed logit, (26.14) shows that the response probabilities given $\delta=\left(\delta _ {1}, \ldots, \delta _ {J}\right)$ are

$$
    P _ {j}(\delta, \alpha)=\int \frac{\exp \left(\delta _ {j}+X _ {j}^{\prime} V\right)}{\sum _ {\ell=1}^{J} \exp \left(\delta _ {\ell}+X _ {\ell}^{\prime} V\right)} d F(V \mid \alpha) d V .
$$

As discussed in Section 26.7 the integral in (26.14) is typically evaluated by numerical simulation. Let $\left\lbrace V _ {1}, \ldots, V _ {G}\right\rbrace$ be i.i.d. pseudo-random draws from $F(V \mid \alpha)$. The simulation estimator is

$$
    \widetilde{P} _ {j}(\delta, \alpha)=\frac{1}{G} \sum _ {g=1}^{G} \frac{\exp \left(\delta _ {j}+X _ {j}^{\prime} V _ {g}\right)}{\sum _ {\ell=1}^{J} \exp \left(\delta _ {\ell}+X _ {\ell}^{\prime} V _ {g}\right)} . \qquad (26.24)
$$

In each market we observe the quantity purchased $Q _ {j}$ of each good and we are assumed to know the number of individuals $M$. The **market share** of good $j$ is defined as $S _ {j}=Q _ {j} / M$ which is a direct estimate of the probability $P _ {j}$. If the number of individuals $M$ is large then $S _ {j}$ approximately equals $P _ {j}$ by the WLLN. The BLP approach assumes that $M$ is large enough that we can treat these two as equal. This implies the set of $J$ equalities

$$
    S _ {j}=\widetilde{P} _ {j}(\delta, \alpha) \qquad (26.25)
$$

where $S=\left(S _ {1}, \ldots, S _ {J}\right)$. The left side of (26.25) is the observed market share of good $j$ (that is, the ratio of sales to individuals in the market). The right side is the estimated probability that the good is selected given the market attributes and parameters. As there are $J$ elements in each of $\delta$ and $S$ (and $\widetilde{P} _ {j}(\delta, \alpha)$ is monotonically increasing in each element of $\delta$ ) there is a one-to-one and invertible mapping between $\delta$ and $S$. Thus given the market shares $S$ and parameters $\alpha$ we can numerically calculate the elements $\delta$ which solve the $J$ equations (26.25).

**Referenced equations:**

$$
    P _ {j}(w, x)=\int P _ {j}(w, x \mid \eta) d F(\eta \mid \alpha) . \qquad (26.14)
$$

**Note (printed slip).** The display for P_j(delta, alpha) prints the duplicated differential dF(V &#124; alpha) dV; read dF(V &#124; alpha) as in (26.14).

**Note (addendum).** In the display for P_j(delta, alpha) and in (26.24), the logit denominator sums only over the J inside goods ell = 1, ..., J, omitting the normalized outside good term 1 = exp(0) despite the model including an outside option with positive share 1 - sum\_{j=1}^J S_j. Without 1 + sum\_{ell=1}^J exp(delta_ell + X_ell' V) in the denominator, sum\_{j=1}^J tilde{P}\_j(delta, alpha) = 1 identically and tilde{P}(delta, alpha) is invariant to adding a constant to delta, so (26.25) cannot hold when the outside good has positive share and is not invertible (moreover, tilde{P}\_j is increasing in delta_j but decreasing in delta_ell for ell != j).

**Note (addendum).** Mathematical completion: Normalizing the outside option $j = 0$ to $U _ {0}^{\ast} = \varepsilon _ {0}$ ($\delta _ {0} = 0, X _ {0} = 0$) with $(\varepsilon _ {0}, \varepsilon _ {1}, \dots, \varepsilon _ {J}) \mid (X, \xi, V) \stackrel{\mathrm{i.i.d.}}{\sim} \text{Type I EV}$ and $V \perp (X, \xi)$ restores the outside-good term $1 = \exp(0)$ in the logit denominator so $s _ {jg}(\delta, \alpha) := \frac{\exp(\delta _ {j} + X _ {j}'V _ {g})}{1 + \sum _ {\ell=1}^{J}\exp(\delta _ {\ell} + X _ {\ell}'V _ {g})}$ ($j = 1, \dots, J$), $\widetilde{P} _ {j}(\delta, \alpha) = \frac{1}{G}\sum _ {g=1}^{G} s _ {jg}(\delta, \alpha)$, and $\widetilde{P} _ {0}(\delta, \alpha) := 1 - \sum _ {j=1}^{J}\widetilde{P} _ {j}(\delta, \alpha) = \frac{1}{G}\sum _ {g=1}^{G}\bigl(1 + \sum _ {\ell=1}^{J}\exp(\delta _ {\ell} + X _ {\ell}'V _ {g})\bigr)^{-1} \gt 0$. Existence and uniqueness of a finite mean-utility vector $\delta \in ℝ^{J}$ solving $S _ {j} = \widetilde{P} _ {j}(\delta, \alpha)$ ($j = 1, \dots, J$) require *strictly positive* observed shares for every inside good AND the outside option, i.e., $S \in \Delta _ {0}^{J} := \lbrace s \in (0, 1)^{J} : \sum _ {j=1}^{J} s _ {j} \lt 1\rbrace$ ($S _ {0} := 1 - \sum _ {j=1}^{J} S _ {j} \gt 0$; if $S _ {j} = 0$ in a finite consumer sample, no finite $\delta _ {j}$ solves (26.25)). For any fixed $\alpha$ and $V _ {1}, \dots, V _ {G}$, $\widetilde{P}(\cdot, \alpha) : ℝ^{J} \to \Delta _ {0}^{J}$ satisfies $\frac{\partial\widetilde{P} _ {j}}{\partial\delta _ {j}} = \frac{1}{G}\sum _ {g=1}^{G} s _ {jg}(1 - s _ {jg}) \gt 0$, $\frac{\partial\widetilde{P} _ {j}}{\partial\delta _ {\ell}} = -\frac{1}{G}\sum _ {g=1}^{G} s _ {jg}s _ {\ell g} \lt 0$ ($\ell \ne j$), and strict row diagonal dominance $\bigl\vert\frac{\partial\widetilde{P} _ {j}}{\partial\delta _ {j}}\bigr\vert - \sum _ {\ell \ne j}\bigl\vert\frac{\partial\widetilde{P} _ {j}}{\partial\delta _ {\ell}}\bigr\vert = \sum _ {\ell=1}^{J}\frac{\partial\widetilde{P} _ {j}}{\partial\delta _ {\ell}} = \frac{1}{G}\sum _ {g=1}^{G} s _ {jg}s _ {0g} \gt 0$, so the Jacobian $\frac{\partial\widetilde{P}(\delta, \alpha)}{\partial\delta'}$ is nonsingular everywhere and $\widetilde{P}(\cdot, \alpha)$ is a global $C^{\infty}$ diffeomorphism onto $\Delta _ {0}^{J}$ (Berry (1994, Theorem)).

**Note.** Section 26.12 BLP Demand Model. Source passage: Ch_26/Ch_26.md, lines 621-667; manuscript p. 847-848.

**Note (references).** (1) Ackerberg, Daniel, C. Lanier Benkard, Steven Berry, and Ariel Pakes (2007): “Econometric tools for analyzing market outcomes,” in James J. Heckman and Edward E. Leamer (editors) *Handbook of Econometrics*, Volume 6A, 4171-4276, North Holland. · [DOI 10.1016/s1573-4412(07)06063-1](https://doi.org/10.1016/s1573-4412%2807%2906063-1) (2) Berry, Steven (1994): “Estimating discrete choice models of product differentiation,” *RAND Journal of Economics*, 25, 242-262. · [DOI 10.2307/2555829](https://doi.org/10.2307/2555829) (3) Berry, Steven, James Levinsohn, and Ariel Pakes (1995): “Automobile prices in market equilibrium,” *Econometrica*, 63, 841-890. · [DOI 10.2307/2171802](https://doi.org/10.2307/2171802) (4) Nevo, Aviv (2001): “Measuring market power in the ready-to-eat cereal industry” *Econometrica*, 69, 307-342. · [DOI 10.1111/1468-0262.00194](https://doi.org/10.1111/1468-0262.00194)
