[Econometrics: records](../README.md) / [`ch16`](README.md)

### Definition (16.18 VECM trend specifications)

**Depends on:** Definition 16.5

**Statement.**
The role of intercepts and trends in cointegrating VECMs gives rise to distinct models. We list some major options.

1. **Trend Model 1**. This specification has no intercept or trend terms

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+e _ {t} .
$$

This is convenient for pedagogy but is not relevant for empirical applications. In Stata use option `trend(none)`.

2. **Trend Model 2**. This specification is appropriate for non-trended series such as interest rates. In this model the intercept is in the cointegrating relationship

$$
    \Delta Y _ {t}=\alpha\left(\beta^{\prime} Y _ {t-1}+\mu\right)+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+e _ {t} .
$$

In Stata use option `trend(rconstant)`.

3. **Trend Model 3**. This is appropriate for series which have possible linear trends. This model has an unconstrained intercept

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+a+e _ {t} .
$$

In this model the level series $Y _ {t}$ is the sum of a linear time trend and a unit root process. The equilibrium error $\beta^{\prime} Y _ {t}$ is stationary so eliminates the linear time trend and the unit root component. In Stata use option `trend(constant)`.

4. **Trend Model 4**. This model extends the VECM model to allow a linear trend in the cointegrating relationship. This model is

$$
    \Delta Y _ {t}=\alpha\left(\beta^{\prime} Y _ {t-1}+\mu t\right)+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+a+e _ {t} .
$$

In this model the level series $Y _ {t}$ is the sum of a linear time trend and a unit root process. The equilibrium error $\beta^{\prime} Y _ {t}$ contains a linear time trend and a stationary process. Thus the cointegrating vector $\beta$ only eliminates the unit root, not the time trend component. In Stata use option `trend(rtrend)`.

5. **Trend Model 5**. This is a further extension allowing an unconstrained trend term

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+\Gamma(\mathrm{L}) \Delta Y _ {t-1}+a+b t+e _ {t} .
$$

In this model the unconstrained trend induces a quadratic time trend into the levels series $Y _ {t}$. This is not a typical modeling choice for applied economic time series. In Stata use option `trend(trend)`.

**Note (addendum).** Mathematical completion: Under the $\text{non-}I(2)$ rank conditions of `Theorem 16.18` (with $\Gamma^{\ast}(1) := 𝑰 _ {m} - \Gamma(1)$ and impact matrix $\boldsymbol{\Xi} := \beta _ {\perp}(\alpha _ {\perp}^{\prime}\Gamma^{\ast}(1)\beta _ {\perp})^{-1}\alpha _ {\perp}^{\prime}$), decomposing any deterministic term into the orthogonal projections $𝑰 _ {m} = \alpha(\alpha^{\prime}\alpha)^{-1}\alpha^{\prime} + \alpha _ {\perp}(\alpha _ {\perp}^{\prime}\alpha _ {\perp})^{-1}\alpha _ {\perp}^{\prime}$ yields the exact levels and equilibrium-error deterministic polynomials across all five Johansen models (Johansen (1995, Section 5.7); Lütkepohl (2005, Section 6.4)): (1) *Model 1*: $𝔼[Y _ {t}] = \beta _ {\perp}\gamma _ {0}$ (from initial conditions), $𝔼[\beta^{\prime}Y _ {t}] = 0$ (${0}$ deterministic parameters). (2) *Model 2* ($a = \alpha\mu$, $\alpha _ {\perp}^{\prime}a = 0$): $𝔼[\Delta Y _ {t}] = 0$ (zero drift in levels!) and $𝔼[\beta^{\prime}Y _ {t}] = -\mu$ ($r$ free intercept parameters). (3) *Model 3* (unrestricted $a \in ℝ^{m}$): $Y _ {t}$ has linear drift $\boldsymbol{\Xi}a\thinspace t$ (nonzero iff $\alpha _ {\perp}^{\prime}a \ne 0$, which vanishes under $\beta^{\prime}\boldsymbol{\Xi} = 0$ so $\beta^{\prime}Y _ {t}$ is trend-free with $𝔼[\beta^{\prime}Y _ {t}] = (\alpha^{\prime}\alpha)^{-1}\alpha^{\prime}(\Gamma^{\ast}(1)\boldsymbol{\Xi} - 𝑰 _ {m})a$; $m$ free parameters). (4) *Model 4* ($\alpha(\beta^{\prime}Y _ {t-1} + \mu t) + a$): $𝔼[\Delta Y _ {t}] = \tau _ {1}$ is unrestricted in $ℝ^{m}$ (specifically $\beta^{\prime}\tau _ {1} = -\mu$ and $\beta _ {\perp}^{\prime}\tau _ {1}$ determined by $\alpha _ {\perp}^{\prime}a$), so $Y _ {t}$ has linear trend $\tau _ {1}t$ and $\beta^{\prime}Y _ {t} + \mu(t + 1)$ is stationary ($m + r$ free parameters). (5) *Model 5* (unrestricted $a + b t$): $\alpha _ {\perp}^{\prime}b \ne 0$ accumulates twice via $\Delta Y _ {t}$ to induce a quadratic trend $\frac{1}{2}\boldsymbol{\Xi}b\thinspace t^{2}$ in $Y _ {t}$ (cancelled by $\beta^{\prime}\boldsymbol{\Xi} = 0$, leaving at most a linear trend in $\beta^{\prime}Y _ {t}$; ${2}m$ free parameters). Notice the nested hierarchy $\text{Model 1} \subset \text{Model 2} \subset \text{Model 3} \subset \text{Model 4} \subset \text{Model 5}$ with parameter dimensions $0 \lt r \lt m \lt m + r \lt 2m$.

**Note.** Lists the five Johansen VECM deterministic specifications: Trend Model 1 (no intercept or trend), Trend Model 2 (restricted intercept $\alpha(\beta' Y _ {t-1} + \mu){}$), Trend Model 3 (unrestricted intercept $a$), Trend Model 4 (restricted linear trend $\alpha(\beta' Y _ {t-1} + \mu t) + a$), and Trend Model 5 (unrestricted linear trend $a + b t$), along with their Stata `vec` options. Section 16.18 Role of Intercept and Trend. Source passage: Ch_16/Ch_16.md, lines 1051-1078; manuscript p. 582-583.

**Note (references).** (1) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001) (2) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)
