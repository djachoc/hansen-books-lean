[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.19 experience at peak wages)

**Depends on:** Example (9.19 confidence set for a ratio), Example (Section 4.19 Empirical Example)

**Statement.**
For example, in the wage equation

$$
    \log (\mathit{wage})=\beta _ {1} \mathit{experience}+\beta _ {2} \mathit{experience}{ }^{2} / 100+\cdots
$$

the highest expected wage occurs at $\mathit{experience}=-50 \beta _ {1} / \beta _ {2}$. From Table 4.1 we have the point estimate $\widehat{\theta}=29.8$ and we can calculate the standard error $s(\widehat{\theta})=0.022$ for a 95\% confidence interval [29.8, 29.9]. However, if we instead invert the linear form of the test we numerically find the interval [29.1, 30.6] which is much larger. From the evidence presented in Section 9.17 we know the first interval can be quite inaccurate and the second interval is greatly preferred.

**Note (printed slip).** The text takes the point estimate “From Table 4.1”; the wage regression with experience and its square is Table 4.2 (Section 4.19).

**Note (addendum).** Mathematical completion (concavity requirement and numerical audit of $s(\widehat{\theta}){}$): First, $x \mapsto \beta _ {1}x + \beta _ {2}x^{2}/100$ attains a unique global *maximum* (rather than minimum or flat line) at $\theta = -50\beta _ {1}/\beta _ {2}$ if and only if $\beta _ {2} \lt 0$. Second, a mathematical check against Table 4.2 (`Example (Section 4.19 Empirical Example)`: $\widehat{\beta} _ {1} = 0.034$, $\sqrt{v _ {11}} = 0.001$, $\widehat{\beta} _ {2} = -0.056$, $\sqrt{v _ {22}} = 0.002$) reveals a numerical slip in the printed delta-method standard error $s(\widehat{\theta}) = 0.022$ (and $[29.8, 29.9]$): applying `Example (9.19 confidence set for a ratio)` to $\theta = -50\beta _ {1}/\beta _ {2}$ with $g := c^{2}v _ {22}/\widehat{\beta} _ {2}^{2} \approx 1.96^{2}(0.002/0.056)^{2} \approx 0.0049 \ll 1$ ($\vert t _ {2}\vert \approx 28 \gg 1.96$) yields the exact Fieller half-width identity $\frac{U _ {\mathrm{F}} - L _ {\mathrm{F}}}{2} = \frac{c}{1 - g}\sqrt{s(\widehat{\theta})^{2} - g\frac{2500(v _ {11}v _ {22} - v _ {12}^{2})}{\widehat{\beta} _ {2}^{2}v _ {22}}} \le \frac{c}{1 - g}\thinspace s(\widehat{\theta}) \approx 1.970\thinspace s(\widehat{\theta})$. Consequently, the inverted linear-form interval $[29.1, 30.6]$ (half-width ${\approx 0.75}$) mathematically implies $s(\widehat{\theta}) \ge 0.75/1.970 \approx 0.38$ (matching $\frac{50}{\vert\widehat{\beta} _ {2}\vert}\sqrt{v _ {11} - 2(\widehat{\beta} _ {1}/\widehat{\beta} _ {2})v _ {12} + (\widehat{\beta} _ {1}/\widehat{\beta} _ {2})^{2}v _ {22}} \approx 0.383$ under $\mathop{\mathrm{corr}}\nolimits(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}) \approx -0.96$, where $0.383 \times \vert\widehat{\beta} _ {2}\vert \approx 0.0215 \simeq 0.022$ accounts for the missing $\vert\widehat{\beta} _ {2}\vert^{-1}$ factor in ${0.022}$); when $\vert t _ {2}\vert \approx 28$ is strongly identified ($g \approx 0.005$), the correctly computed delta-method interval $29.8 \pm 1.96(0.383) \approx [29.1, 30.6]$ and the Fieller interval nearly coincide, whereas Fieller's advantage becomes decisive when $\vert t _ {2}\vert$ is moderate or small.

**Note.** Table 4.2 (Section 4.19) supplies the wage regression estimates. Section 9.19 Confidence Intervals by Test Inversion. Source passage: Ch_09/Ch_09.md, lines 841-847; manuscript p. 244.
