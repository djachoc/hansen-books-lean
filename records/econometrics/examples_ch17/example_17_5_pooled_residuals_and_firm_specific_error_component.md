[Econometrics: records](../README.md) / [`examples_ch17`](README.md)

### Example (17.5 pooled residuals and firm-specific error component)

**Depends on:** Example (17.2 Compustat firm investment panel Invest1993), Example (17.4 pooled regression of firm investment equation), Definition (17.5 one-way error component model)

**Statement.**
To illustrate why an error-component structure such as (17.4) might be appropriate, examine Table 17.1. In the final column we have included the pooled regression residuals $\widehat{e} _ {i t}$ for these observations. (There is no residual for the first year for each firm due to the lack of lagged regressors for this observation.) What is quite striking is that the residuals for the second firm (\#209) are all negative, clustering around -0.25. While informal, this suggests that it may be appropriate to model these errors using (17.4), expecting that firm \#209 has a large negative value for its individual effect $u$.

**Referenced equations:**

$$
    e _ {i t}=u _ {i}+\varepsilon _ {i t} \qquad (17.4)
$$

**Note (addendum).** Mathematical completion: For firm ${\char"23}209$ across $1988\text{--}1991$, the four observed pooled residuals $(-0.244, -0.257, -0.226, -0.283)$ have sample mean $\bar{\widehat{e}} _ {209} = -1.010/4 = -0.2525$ and within-firm sample standard deviation ${0.0241}$, whereas for firm ${\char"23}32$ across $1971\text{--}1977$ the seven residuals have mean $\bar{\widehat{e}} _ {32} = 0.417/7 \approx +0.0596$. Under the one-way random-effects specification `Assumption 17.1`, persistent same-sign clustering within a firm reflects positive intra-class error correlation $\mathop{\mathrm{corr}}\nolimits(e _ {is}, e _ {it} \mid 𝑿 _ {i}) = \sigma _ {u}^{2}/(\sigma _ {u}^{2} + \sigma _ {\varepsilon}^{2})$ for $s \ne t$.

**Note.** Section 17.5 One-Way Error Component Model. Source passage: Ch_17/Ch_17.md, lines 185-185; manuscript p. 605.
