[Econometrics: records](../README.md) / [`ch18`](README.md)

### Definition (18.4 heterogeneous treatment effect and homogeneous control restriction)

**Depends on:** Definition (18.2 basic difference-in-difference model)

**Statement.**
The basic difference-in-difference model has two aggregate units (e.g. states) and two time periods. Additional information can be obtained if there are multiple units or multiple time periods. In this section we focus on the case of multiple units. There can be multiple treatment units, multiple control units, or both. In this section we suppose that the number of periods is $T=2$. Let $N _ {1} \geq 1$ be the number of untreated (control) units, and $N _ {2} \geq 1$ be the number of treated units, with $N=N _ {1}+N _ {2}$.

The basic regression model

$$
    Y _ {i t}=\theta D _ {i t}+u _ {i}+v _ {t}+\varepsilon _ {i t}
$$

imposes two strong restrictions. First, that all units are equally affected by time as $v _ {t}$ is common across $i$. Second, that the treatment effect $\theta$ is common across all treated units.

In contrast, when the treatment effect $\theta$ varies we call this a **heterogeneous treatment effect**. It is not a violation of the treatment effect framework but it can be considerably more complicated to analyze. (A model which incorrectly imposes a homogeneous treatment effect is misspecified and produces inconsistent estimates.)

In contrast, if the control effect were heterogeneous then the difference-in-difference estimation strategy is misspecified. The method relies on the ability to identify a credible control sample. Therefore if a test for equal control effects rejects the hypothesis of homogeneous control effects this should be taken as evidence against interpretation of the difference-in-difference parameter as a treatment effect.

**Note (addendum).** Mathematical completion: The parenthetical remark that imposing a homogeneous $\theta$ "produces inconsistent estimates" requires distinguishing $\mathrm{ATT}$ from $\mathrm{ATE}$ and $T = 2$ common timing from general panels. In the balanced $T = 2$ common-timing design of Section 18.4 ($D _ {i1} = 0$, $D _ {i2} = G _ {i} \in \lbrace0, 1\rbrace$, $N _ {1} \ge 1$ control units, $N _ {2} \ge 1$ treated units, no controls) with heterogeneous treatment effects $\theta _ {i} := Y _ {i2}(1) - Y _ {i2}(0)$ and homogeneous expected control trend $𝔼[Y _ {i2}(0) - Y _ {i1}(0) \mid 𝑮] = \delta _ {0}$, two-way fixed effects OLS on (18.3) equals $\widehat{\theta} _ {\mathrm{TWFE}} = N _ {2}^{-1}\sum _ {G _ {i}=1}(Y _ {i2} - Y _ {i1}) - N _ {1}^{-1}\sum _ {G _ {i}=0}(Y _ {i2} - Y _ {i1})$, which *is* conditionally unbiased ($𝔼[\widehat{\theta} _ {\mathrm{TWFE}} \mid 𝑮] = N _ {2}^{-1}\sum _ {G _ {i}=1}𝔼[\theta _ {i} \mid 𝑮]$) and consistent (as $N _ {1}, N _ {2} \to \infty$ under i.i.d. sampling) for $\mathrm{ATT} _ {2} = 𝔼[\theta _ {i} \mid G _ {i} = 1]$ (with micro-data across $N _ {2}$ treated regions of sizes $m _ {r}$, it estimates the restaurant-weighted convex average $\sum _ {r=1}^{N _ {2}}(m _ {r}/\sum _ {s=1}^{N _ {2}} m _ {s})\mathrm{ATT} _ {2,r}$). Inconsistency arises relative to the overall $\mathrm{ATE} _ {2} = 𝔼[\theta _ {i}]$ when $𝔼[\theta _ {i} \mid G _ {i} = 1] \ne 𝔼[\theta _ {i} \mid G _ {i} = 0]$, or relative to any convexly weighted treatment effect under staggered adoption ($T \ge 3$; Wooldridge (2025, Eq. 5.8)) or uninteracted covariates / multi-unit group treatment shares (Arkhangelsky and Imbens (2024, Sections 2.1–2.2)). Conversely, if untreated trend means $𝔼[Y _ {i2}(0) - Y _ {i1}(0) \mid R _ {i} = r] = \delta _ {r}$ vary across sub-groups, parallel trends fails whenever treated and control units weight $\delta _ {r}$ differently, biasing $\widehat{\theta} _ {\mathrm{TWFE}}$ by $𝔼[\Delta Y _ {i}(0) \mid G _ {i} = 1] - 𝔼[\Delta Y _ {i}(0) \mid G _ {i} = 0]$.

**Note.** Section 18.4 Multiple Units. Source passage: Ch_18/Ch_18.md, lines 141-149, 157-157, 161-161; manuscript p. 658-659.

**Note (references).** (1) Arkhangelsky, D. and Imbens, G. W. (2024). "Fixed effects and the generalized Mundlak estimator." The Review of Economic Studies, 91(5), 2545–2571. · [DOI 10.1093/restud/rdad089](https://doi.org/10.1093/restud/rdad089) (2) Wooldridge, J. M. (2025). "Two-way fixed effects, the two-way Mundlak regression, and difference-in-differences estimators." Empirical Economics, 69, 2545–2587. · [DOI 10.1007/s00181-025-02807-z](https://doi.org/10.1007/s00181-025-02807-z)
