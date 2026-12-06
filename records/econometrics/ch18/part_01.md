[Econometrics: records](../README.md) / [`ch18`](../ch18.md) / part 1 of 2

### Definition (18.2 difference and difference-in-difference estimators)

**Depends on:** none

**Statement.**
This estimate - the change in employment - could be called a **difference estimator**. It is the change in employment coincident with the change in policy. A difficulty in interpretation is that all employment change is attributed to the policy. It does not provide direct evidence of the counterfactual - what would have happened if the minimum wage had not been increased.

A **difference in difference estimator** improves on a difference estimator by comparing the change in the treatment sample with a comparable change in a control sample.

**Referenced equations:**

$$
    Y _ {i t}=\beta _ {0}+\beta _ {1} \mathit{State} _ {i}+\beta _ {2} \mathit{Time} _ {t}+\theta D _ {i t}+\varepsilon _ {i t} . \qquad (18.1)
$$

**Note (addendum).** Mathematical completion: (1) *Exact* ${2 \times 2}$ *OLS algebraic equivalence and rank condition*: For any sample $𝒮$ (balanced panel, unbalanced panel, or repeated cross-sections) with group dummy $G _ {i} = \mathit{State} _ {i} \in \lbrace0, 1\rbrace$, period dummy $T _ {t} = \mathit{Time} _ {t} \in \lbrace0, 1\rbrace$, and $D _ {i t} = G _ {i}T _ {t}$, let $B _ {gt}(i, t) := \mathbb{1}\lbrace G _ {i} = g, T _ {t} = t\rbrace$ denote the four mutually orthogonal cell indicators with cell counts $n _ {gt} := \sum _ {(i,t) \in 𝒮} B _ {gt}(i, t)$ and cell means $\bar{Y} _ {gt} := n _ {gt}^{-1}\sum _ {(i,t) \in 𝒮} B _ {gt}(i, t)Y _ {it}$ for $(g, t) \in \lbrace0, 1\rbrace^{2}$. Since $(1, G _ {i}, T _ {t}, G _ {i}T _ {t}) = (B _ {00}, B _ {10}, B _ {01}, B _ {11})𝑳$ for a ${4 \times 4}$ upper-triangular matrix $𝑳$ with $\det(𝑳) = 1$, the regressor Gram matrix $𝑿^{\prime}𝑿 = 𝑳^{\prime}\mathop{\mathrm{diag}}\nolimits(n _ {00}, n _ {10}, n _ {01}, n _ {11})𝑳$ is positive definite ($\mathop{\mathrm{rank}}\nolimits(𝑿) = 4$) if and only if all four cells are non-empty ($n _ {00}, n _ {10}, n _ {01}, n _ {11} \ge 1$). Under this condition, solving $𝑳(\widehat{\beta} _ {0}, \widehat{\beta} _ {1}, \widehat{\beta} _ {2}, \widehat{\theta})^{\prime} = (\bar{Y} _ {00}, \bar{Y} _ {10}, \bar{Y} _ {01}, \bar{Y} _ {11})^{\prime}$ yields the exact finite-sample identities $\widehat{\beta} _ {0} = \bar{Y} _ {00}$, $\widehat{\beta} _ {1} = \bar{Y} _ {10} - \bar{Y} _ {00}$, $\widehat{\beta} _ {2} = \bar{Y} _ {01} - \bar{Y} _ {00}$, and $\widehat{\theta} = (\bar{Y} _ {11} - \bar{Y} _ {10}) - (\bar{Y} _ {01} - \bar{Y} _ {00})$. (2) *Nonparametric ATT identification*: Let $(Y _ {i0}(0), Y _ {i1}(0), Y _ {i0}(1), Y _ {i1}(1))$ be integrable potential outcomes ($𝔼\vert Y _ {it}(d)\vert \lt \infty$) under never-treated ($d = 0$) and treated ($d = 1$) regimes, with conditioning positivity $ℙ(G _ {i} = 1) \in (0, 1)$. Under SUTVA/consistency $Y _ {i t} = G _ {i}Y _ {i t}(1) + (1 - G _ {i})Y _ {i t}(0)$, no anticipation $𝔼[Y _ {i0}(1) - Y _ {i0}(0) \mid G _ {i} = 1] = 0$ (Wooldridge (2025, Eq. 4.3)), and parallel trends $𝔼[Y _ {i1}(0) - Y _ {i0}(0) \mid G _ {i} = 1] = 𝔼[Y _ {i1}(0) - Y _ {i0}(0) \mid G _ {i} = 0]$ (Wooldridge (2025, Eq. 4.5)), the population difference-in-differences estimand satisfies $(𝔼[Y _ {i1} \mid G _ {i} = 1] - 𝔼[Y _ {i0} \mid G _ {i} = 1]) - (𝔼[Y _ {i1} \mid G _ {i} = 0] - 𝔼[Y _ {i0} \mid G _ {i} = 0])$ ${} = 𝔼[Y _ {i1}(1) - Y _ {i0}(0) \mid G _ {i} = 1] - 𝔼[Y _ {i1}(0) - Y _ {i0}(0) \mid G _ {i} = 1]$ ${} = 𝔼[Y _ {i1}(1) - Y _ {i1}(0) \mid G _ {i} = 1]$ ${} = \mathrm{ATT} _ {1}$ without assuming constant treatment effects (in repeated cross-sections where samples are drawn independently at $t \in \lbrace0, 1\rbrace$, this step additionally requires compositional stability $𝔼[Y _ {t}(0) \mid G = g, T = t] = 𝔼[Y _ {t}(0) \mid G = g]$).

**Note.** Introduced in the context of the Card and Krueger (1994) minimum-wage application; in the saturated two-group two-period regression (18.1), the difference-in-difference estimator equals the interaction coefficient on the treatment indicator. Section 18.2 Minimum Wage in New Jersey. Source passage: Ch_18/Ch_18.md, lines 27-29; manuscript p. 655.

**Note (references).** (1) Card, David and Alan B Krueger (1994): “Minimum wages and employment: A case study of the fast-food industry in New Jersey and Pennsylvania,” *American Economic Review*, 84, 772-793. · [Working-paper DOI 10.3386/w4509](https://doi.org/10.3386/w4509) (2) Wooldridge, J. M. (2025). "Two-way fixed effects, the two-way Mundlak regression, and difference-in-differences estimators." Empirical Economics, 69, 2545–2587. · [DOI 10.1007/s00181-025-02807-z](https://doi.org/10.1007/s00181-025-02807-z)

---

### Definition (18.2 basic difference-in-difference model)

**Depends on:** Definition (18.2 difference and difference-in-difference estimators)

**Statement.**
Equation (18.3) is the basic difference-in-difference model. It is a two-way fixed effects regression of the response $Y _ {i t}$ on a binary policy $D _ {i t}$. The coefficient $\theta$ corresponds to the double difference in sample means and can be interpreted as the policy impact (also called the treatment effect) of $D$ on $Y$. (We discuss identification in the next section.) Our presentation (and the Card-Krueger example) focuses on the basic case of two aggregate units (states) and two time periods. The regression formulation (18.3) is convenient as it can be easily generalized to allow for multiple states and time periods. Doing so provides more convincing evidence of an identified policy effect. The equation (18.3) can also be generalized by changing the trend specification and by using a continuous treatment variable.

**Referenced equations:**

$$
    Y _ {i t}=\theta D _ {i t}+u _ {i}+v _ {t}+\varepsilon _ {i t} \qquad (18.3)
$$

**Note (addendum).** Mathematical completion: In (18.3), $(u _ {1}, \dots, u _ {N}, v _ {1}, \dots, v _ {T})$ has one additive collinearity ($u _ {i} \mapsto u _ {i} + c$, $v _ {t} \mapsto v _ {t} - c$, resolved by normalizing $v _ {1} = 0$ or $\sum _ {t=1}^{T} v _ {t} = 0$), and in a balanced panel $\widehat{\theta} _ {\mathrm{TWFE}}$ is uniquely defined if and only if $\sum _ {i=1}^{N}\sum _ {t=1}^{T}\ddot{D} _ {it}^{2} \gt 0$ (ruling out $D _ {i t} = a _ {i} + b _ {t}$). Equivalence of $\widehat{\theta} _ {\mathrm{TWFE}}$ to a double difference and its causal interpretation depend sharply on panel balance and treatment timing: (1) Under *common timing* $D _ {i t} = G _ {i}P _ {t}$ ($G _ {i}, P _ {t} \in \lbrace0, 1\rbrace$, $\bar{G}, \bar{P} \in (0, 1){}$) in a *balanced* $N \times T$ panel, $\ddot{D} _ {it} = (G _ {i} - \bar{G})(P _ {t} - \bar{P})$, so $\sum _ {i,t}\ddot{D} _ {it}^{2} = NT\bar{G}(1 - \bar{G})\bar{P}(1 - \bar{P})$ and $\widehat{\theta} _ {\mathrm{TWFE}} = (\bar{Y} _ {1,\mathrm{post}} - \bar{Y} _ {1,\mathrm{pre}}) - (\bar{Y} _ {0,\mathrm{post}} - \bar{Y} _ {0,\mathrm{pre}})$ equals ${2 \times 2}$ pooled OLS on $(1, G _ {i}, P _ {t}, G _ {i}P _ {t})$ as well as the two-way Mundlak regression on $(1, D _ {it}, \bar{D} _ {i\cdot}, \bar{D} _ {\cdot t})$ (Mundlak (1978); Wooldridge (2025, Theorem 3.1 and Eq. 3.5), since $\bar{D} _ {i\cdot} = \bar{P}G _ {i}$ and $\bar{D} _ {\cdot t} = \bar{G}P _ {t}$); in an *unbalanced* panel, $\widehat{\theta} _ {\mathrm{TWFE}}$ generally differs from ${2 \times 2}$ pooled OLS unless augmented by the unit averages $\overline{fr} _ {i}$ of the observed time dummies $f r _ {t}$ and their interactions $G _ {i}\cdot\overline{fr} _ {i}$ with the treated-group dummy (Wooldridge (2019, Proposition 2.1); Wooldridge (2025, Eqs. 10.4–10.6)). (2) Under *staggered adoption* ($T \ge 3$) with heterogeneous treatment effects $\tau _ {it} = Y _ {it}(1) - Y _ {it}(0)$, parallel trends and no anticipation ($𝔼[Y _ {it}(0) \mid 𝑫] = \alpha _ {i} + \gamma _ {t}$) together with $\sum _ {t}\ddot{D} _ {it} = \sum _ {i}\ddot{D} _ {it} = 0$ and $\sum _ {i,t}\ddot{D} _ {it}D _ {it} = \sum _ {i,t}\ddot{D} _ {it}^{2}$ yield $𝔼[\widehat{\theta} _ {\mathrm{TWFE}} \mid 𝑫] = \sum _ {(i,t): D _ {it}=1} w _ {it}𝔼[\tau _ {it} \mid 𝑫]$ with affine weights $w _ {it} = (1 - \bar{D} _ {i\cdot} - \bar{D} _ {\cdot t} + \bar{D}) / \sum _ {j,s}\ddot{D} _ {js}^{2}$ satisfying $\sum _ {D _ {it}=1} w _ {it} = 1$ that become *strictly negative* whenever $\bar{D} _ {i\cdot} + \bar{D} _ {\cdot t} - \bar{D} \gt 1$ (for example, with $N = 2, T = 3$, $D _ {1\cdot} = (0, 1, 1)$, $D _ {2\cdot} = (0, 0, 1)$, and noiseless $\tau _ {12} = 1, \tau _ {13} = 4, \tau _ {23} = 1 \gt 0$, the weights are $(w _ {12}, w _ {13}, w _ {23}) = (1, -1/2, 1/2)$ and $\widehat{\theta} _ {\mathrm{TWFE}} = -1/2 \lt 0$; De Chaisemartin and d'Haultfoeuille (2020); Goodman-Bacon (2021); Wooldridge (2025, Eq. 5.8)), whereas replacing $\theta D _ {it}$ by cohort-by-period interactions $\sum _ {g=q}^{T}\sum _ {s=g}^{T}\tau _ {gs}(D _ {it}\cdot dg _ {i}\cdot fs _ {t})$ (Extended TWFE, Wooldridge (2025, Eq. 5.9)) identifies every cohort-period $\mathrm{ATT} _ {gs}$.

**Note.** Section 18.2 Minimum Wage in New Jersey. Source passage: Ch_18/Ch_18.md, lines 77-77; manuscript p. 656.

**Note (references).** (1) de Chaisemartin, Clément and Xavier D'Haultfœuille (2020): “Two-way fixed effects estimators with heterogeneous treatment effects,” *American Economic Review*, 110, 2964-2996. · [DOI 10.1257/aer.20181169](https://doi.org/10.1257/aer.20181169) (2) Goodman-Bacon, Andrew (2021): “Difference-in-differences with variation in treatment timing,” *Journal of Econometrics*, 225, 254-277. · [DOI 10.1016/j.jeconom.2021.03.014](https://doi.org/10.1016/j.jeconom.2021.03.014) (3) Mundlak, Y. (1978). "On the Pooling of Time Series and Cross Section Data." Econometrica, 46(1), 69–85. · [DOI 10.2307/1913646](https://doi.org/10.2307/1913646) (4) Wooldridge, J. M. (2019). "Correlated random effects models with unbalanced panels." Journal of Econometrics, 211, 137–150. · [DOI 10.1016/j.jeconom.2018.12.010](https://doi.org/10.1016/j.jeconom.2018.12.010) (5) Wooldridge, J. M. (2025). "Two-way fixed effects, the two-way Mundlak regression, and difference-in-differences estimators." Empirical Economics, 69, 2545–2587. · [DOI 10.1007/s00181-025-02807-z](https://doi.org/10.1007/s00181-025-02807-z)

---

### Definition (18.2 difference-in-difference model with controls)

**Depends on:** Definition (18.2 basic difference-in-difference model)

**Statement.**
Another common generalization is to augment the regression with controls $X _ {i t}$. This model is

$$
    Y _ {i t}=\theta D _ {i t}+X _ {i t}^{\prime} \beta+u _ {i}+v _ {t}+\varepsilon _ {i t} \qquad (18.5)
$$

**Note (addendum).** Mathematical completion: Well-posedness of two-way fixed effects OLS on (18.5) requires $\sum _ {i,t}\ddot{Z} _ {it}\ddot{Z} _ {it}^{\prime} \gt 0$ for $Z _ {it} = (D _ {it}, X _ {it}^{\prime})^{\prime}$ (any purely unit-invariant or time-invariant components of $X _ {i t}$ are collinear with $u _ {i} + v _ {t}$ and must be omitted). Causally, augmenting DiD with controls $X _ {i t}$ requires two conditions beyond additive linearity: (1) *No Bad Controls* $X _ {i t}(1) = X _ {i t}(0)$ (Wooldridge (2025, Assumption NBC and Eq. 10.1)), since conditioning on post-treatment covariates affected by $D _ {i t}$ blocks indirect causal channels $D _ {it} \to X _ {it} \to Y _ {it}$ and induces selection bias; and (2) *correct trend and heterogeneity interactions*, because (18.5) omits period-by-covariate terms $fs _ {t}\cdot X _ {i}$ needed when conditional parallel trends $𝔼[Y _ {it}(0) - Y _ {i1}(0) \mid 𝑫 _ {i}, X _ {i}] = 𝔼[Y _ {it}(0) - Y _ {i1}(0) \mid X _ {i}]$ depend on $X _ {i}$ (Wooldridge (2025, Eqs. 4.7–4.9)) as well as cohort-centered moderating interactions $D _ {it}\cdot(X _ {i} - \bar{X} _ {1})^{\prime}\delta$, without which heterogeneous treatment effects $\tau(X _ {i})$ can prevent fixed-effects OLS from estimating any convexly weighted average treatment effect (Arkhangelsky and Imbens (2024, Section 2.2); Wooldridge (2025, Section 10.1)).

**Note.** Section 18.2 Minimum Wage in New Jersey. Source passage: Ch_18/Ch_18.md, lines 79-83; manuscript p. 656.

**Note (references).** (1) Arkhangelsky, D. and Imbens, G. W. (2024). "Fixed effects and the generalized Mundlak estimator." The Review of Economic Studies, 91(5), 2545–2571. · [DOI 10.1093/restud/rdad089](https://doi.org/10.1093/restud/rdad089) (2) Wooldridge, J. M. (2025). "Two-way fixed effects, the two-way Mundlak regression, and difference-in-differences estimators." Empirical Economics, 69, 2545–2587. · [DOI 10.1007/s00181-025-02807-z](https://doi.org/10.1007/s00181-025-02807-z)

---

### Definition (18.3 two-way within-transformed regressor vector)

**Depends on:** Definition (18.2 difference-in-difference model with controls)

**Statement.**
Recall the two-way within transformation (17.65) and set $\ddot{Z} _ {i t}=\left(\ddot{D} _ {i t}, \ddot{X} _ {i t}^{\prime}\right)^{\prime}$.

**Referenced equations:**

$$
    \ddot{Y} _ {i t}=Y _ {i t}-\bar{Y} _ {i}-\widetilde{Y} _ {t}+\bar{Y} \qquad (17.65)
$$

**Note (addendum).** Mathematical completion: Formula (17.65) $\ddot{Z} _ {it} = Z _ {it} - \bar{Z} _ {i} - \widetilde{Z} _ {t} + \bar{Z}$ (with $\bar{Z} _ {i} = T^{-1}\sum _ {t=1}^{T} Z _ {it}$, $\widetilde{Z} _ {t} = N^{-1}\sum _ {i=1}^{N} Z _ {it}$, and $\bar{Z} = (NT)^{-1}\sum _ {i=1}^{N}\sum _ {t=1}^{T} Z _ {it}$) equals the orthogonal projection residual annihilating unit and time indicators *only in a balanced* $N \times T$ *panel*, where stacking $t = 1, \dots, T$ within $i = 1, \dots, N$ yields the symmetric idempotent Kronecker projector $𝑴 _ {\mathrm{TW}} = (𝑰 _ {N} - N^{-1}𝟏 _ {N}𝟏 _ {N}^{\prime}) \otimes (𝑰 _ {T} - T^{-1}𝟏 _ {T}𝟏 _ {T}^{\prime})$ of rank $(N - 1)(T - 1)$ for $N, T \ge 2$. Two consequences matter for formalization: first, $\ddot{Z} _ {it}$ couples unit $i$ to all other units $j \ne i$ through $\widetilde{Z} _ {t}$ and $\bar{Z}$ (so population moments $𝔼[\ddot{Z} _ {it}\ddot{Z} _ {it}^{\prime}]$ require a joint $N$-unit probability model); second, in an *unbalanced* panel, unit and time demeaning projectors do not commute, so (17.65) does not annihilate $u _ {i} + v _ {t}$ and $\ddot{Z} _ {it}$ must be defined as the exact OLS residual from projecting $Z _ {i t}$ onto the span of unit and time dummies (`Procedure (17.27 two-step residual regression for unbalanced two-way fixed effects)`).

**Note.** Section 18.3 Identification. Source passage: Ch_18/Ch_18.md, lines 100-100; manuscript p. 657.

---

### Theorem 18.1

**Depends on:** Definition (18.2 difference-in-difference model with controls), Definition (18.3 two-way within-transformed regressor vector), Theorem 2.12

**Regime.** panel (i = 1..N, t = 1..T, cross-unit sampling scheme not stated); additive linear two-way fixed-effects potential-outcomes equation; E[ddot_Z\_{it} ddot_Z\_{it}'] > 0; E[X\_{it} varepsilon\_{is}] = 0 for all t, s; D\_{it} independent of varepsilon\_{is} conditional on (X\_{i1}, ..., X\_{iT}) for all t, s

**Delivers.** identification of coefficient theta in (18.5) as the average causal effect of D on Y conditional on X

**Statement.**
Theorem 18.1 Suppose the following conditions hold:

1. $Y _ {i t}=\theta D _ {i t}+X _ {i t}^{\prime} \beta+u _ {i}+v _ {t}+\varepsilon _ {i t}$.
2. $𝔼\left[\ddot{Z} _ {i t} \ddot{Z} _ {i t}^{\prime}\right]\gt0$.
3. $𝔼\left[X _ {i t} \varepsilon _ {i s}\right]=0$ for all $t$ and $s$.
4. Conditional on $X _ {i 1}, X _ {i 2}, \ldots, X _ {i T}$ the random variables $D _ {i t}$ and $\varepsilon _ {i s}$ are statistically independent for all $t$ and $s$.

Then the coefficient $\theta$ in (18.5) equals the average causal effect for $D$ on $Y$ conditional on $X$.

**Referenced equations:**

$$
    Y _ {i t}=\theta D _ {i t}+X _ {i t}^{\prime} \beta+u _ {i}+v _ {t}+\varepsilon _ {i t} \qquad (18.5)
$$

$$
    \ddot{Y} _ {i t}=Y _ {i t}-\bar{Y} _ {i}-\widetilde{Y} _ {t}+\bar{Y} \qquad (17.65)
$$

**Proof.**
To show Theorem 18.1 apply the two-way within transformation (17.65) to (18.5). We obtain

$$
    \ddot{Y} _ {i t}=\theta \ddot{D} _ {i t}+\ddot{X} _ {i t}^{\prime} \beta+\ddot{\varepsilon} _ {i t} .
$$

Under Condition 2 the projection coefficients $(\theta, \beta)$ are uniquely defined and under Conditions 3 and 4 they equal the linear regression coefficients. Thus $\theta$ is the regression derivative with respect to $D$. Condition 4 implies that conditional on $\ddot{X} _ {i t}$ the random variables $\ddot{D} _ {i t}$ and $\ddot{\varepsilon} _ {i s}$ are statistically independent. Theorem 2.12 shows that the regression derivative $\theta$ equals the average causal effect as stated.

**Note (addendum).** The proof claims that Conditions 3 and 4 make (${\theta, \beta}$) the linear regression coefficients of $\ddot{Y} _ {i t}$ on ($\ddot{D} _ {i t}, \ddot{X} _ {i t}$) and that Condition 4 implies statistical independence of $\ddot{D} _ {i t}$ and $\ddot{\varepsilon} _ {i s}$ conditional on $\ddot{X} _ {i t}$. Neither step follows as stated: zero covariance $𝔼[X _ {i t}\varepsilon _ {i s}] = 0$ in Condition 3 does not imply $𝔼[\ddot{D} _ {i t}\ddot{\varepsilon} _ {i t}] = 0$ when both $D _ {i t}$ and $\varepsilon _ {i s}$ depend nonlinearly on ($X _ {i 1}, \ldots, X _ {i T}$), and independence conditional on the full sequence ($X _ {i 1}, \ldots, X _ {i T}$) does not imply independence conditional on the demeaned regressor $\ddot{X} _ {i t}$ alone.

**Note (addendum).** Mathematical completion (valid proof of Theorem 18.1): (1) *Repaired `Mathlib`-ready hypotheses*: Assume a balanced panel with $N \ge 2, T \ge 2$, finite second moments $𝔼[\Vert Z _ {it}\Vert^{2}] \lt \infty$ and $𝔼[\varepsilon _ {it}^{2}] \lt \infty$ for $Z _ {it} = (D _ {it}, X _ {it}^{\prime})^{\prime}$, No Bad Controls $X _ {i t}(1) = X _ {i t}(0) = X _ {i t}$ in the structural potential-outcomes equation $Y _ {it}(d) = \theta d + X _ {it}^{\prime}\beta + u _ {i} + v _ {t} + \varepsilon _ {it}$, mutual independence of $\lbrace(D _ {i1}, \dots, D _ {iT}, X _ {i1}, \dots, X _ {iT}, \varepsilon _ {i1}, \dots, \varepsilon _ {iT})\rbrace _ {i=1}^{N}$ across units $i$, nonsingularity $𝑸 _ {\mathrm{TW}} := (NT)^{-1}\sum _ {i=1}^{N}\sum _ {t=1}^{T}𝔼[\ddot{Z} _ {it}\ddot{Z} _ {it}^{\prime}] \gt 0$ (which reduces to Condition 2 under identical distribution across $(i, t){}$), Condition 4 ($D _ {it} {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \varepsilon _ {is} \mid X _ {i}$ for all $t, s$, where $X _ {i} := (X _ {i1}, \dots, X _ {iT}){}$), and *strict conditional mean exogeneity* $𝔼[\varepsilon _ {is} \mid X _ {i}] = 0$ a.s. for all $s \in \lbrace1, \dots, T\rbrace$ in place of Condition 3. (2) *Counterexample to literal Conditions 1–4*: Take i.i.d. units with $T = 2$, $X _ {i1} \sim \mathrm{N}(0, 1)$, $X _ {i2} = 0$, $\varepsilon _ {i1} = X _ {i1}^{2} - 1$, $\varepsilon _ {i2} = 0$, $D _ {i1} = X _ {i1}^{2} - 1 + \eta _ {i}$ ($\eta _ {i} \sim \mathrm{N}(0, 1)$ independent of $X _ {i1}$), and $D _ {i2} = 0$; then Conditions 1–4 all hold ($𝔼[X _ {i1}(X _ {i1}^{2} - 1)] = 𝔼[X _ {i1}^{3}] = 0$ and $\varepsilon _ {is}$ is $X _ {i}$-measurable hence conditionally independent of $D _ {i t}$ given $X _ {i}$), yet $𝔼[\ddot{D} _ {i1}\ddot{\varepsilon} _ {i1}]/𝔼[\ddot{D} _ {i1}^{2}] = 2/3 \ne 0$ biases the population two-way within projection slope of $\ddot{Y} _ {it}$ on $(\ddot{D} _ {it}, \ddot{X} _ {it})$ to $\theta + 2/3 \ne \theta$. (3) *Complete proof*: Under the repaired hypotheses, fix any $i, j \in \lbrace1, \dots, N\rbrace$ and $t, s \in \lbrace1, \dots, T\rbrace$. For $j = i$, `hansen_2022_probabilitystatistics :: Theorem 4.13` (Law of Iterated Expectations) and $𝔼[\varepsilon _ {is} \mid X _ {i}] = 0$ yield $𝔼[X _ {it}\varepsilon _ {is}] = 𝔼[X _ {it}𝔼[\varepsilon _ {is} \mid X _ {i}]] = 0$, while Condition 4 gives $𝔼[D _ {it}\varepsilon _ {is} \mid X _ {i}] = 𝔼[D _ {it} \mid X _ {i}]𝔼[\varepsilon _ {is} \mid X _ {i}] = 0$ a.s. and hence $𝔼[D _ {it}\varepsilon _ {is}] = 0$; for $j \ne i$, cross-unit independence and $𝔼[\varepsilon _ {js}] = 𝔼[𝔼[\varepsilon _ {js} \mid X _ {j}]] = 0$ give $𝔼[Z _ {it}\varepsilon _ {js}] = 𝔼[Z _ {it}]𝔼[\varepsilon _ {js}] = 0$. Since $\ddot{Z} _ {it}$ and $\ddot{\varepsilon} _ {it}$ are linear combinations of $\lbrace Z _ {jr}\rbrace _ {j,r}$ and $\lbrace\varepsilon _ {ks}\rbrace _ {k,s}$, bilinearity gives $𝔼[\ddot{Z} _ {it}\ddot{\varepsilon} _ {it}] = 0$ for all $(i, t)$. Applying (17.65) to Condition 1 eliminates $u _ {i} + v _ {t}$ to give $\ddot{Y} _ {it} = \ddot{Z} _ {it}^{\prime}(\theta, \beta^{\prime})^{\prime} + \ddot{\varepsilon} _ {it}$ while permitting arbitrary correlation of $(D _ {i}, X _ {i})$ with $(u _ {i}, v _ {t})$, so $(\theta, \beta^{\prime})^{\prime} = 𝑸 _ {\mathrm{TW}}^{-1}\bigl((NT)^{-1}\sum _ {i,t}𝔼[\ddot{Z} _ {it}\ddot{Y} _ {it}]\bigr)$ is uniquely identified. Finally, $Y _ {it}(1) - Y _ {it}(0) = \theta$ identically under Condition 1 and $X _ {i t}(1) = X _ {i t}(0)$, so $𝔼[Y _ {it}(1) - Y _ {it}(0) \mid X _ {it}] = 𝔼[Y _ {it}(1) - Y _ {it}(0) \mid X _ {i}] = \theta$ directly without invoking the invalid step $\ddot{D} _ {it} {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \ddot{\varepsilon} _ {is} \mid \ddot{X} _ {it}$.

**Note.** The proof is given in the narrative passage opening 'To show Theorem 18.1' immediately after the four condition-commentary paragraphs following the statement box. The four paragraphs immediately following the statement box interpret Conditions 1-4 (additive separability, nonsingular two-way within design requiring variation across both time and individuals, regressor exogeneity, and conditional independence of treatment ruling out coincident shocks and anticipation or feedback effects). Section 18.3 Identification. Source passage: Ch_18/Ch_18.md, lines 102-109; proof lines 119-125; manuscript p. 657.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch18/DifferenceInDifferences.lean#L305-L369)

---

[Next part](part_02.md)
