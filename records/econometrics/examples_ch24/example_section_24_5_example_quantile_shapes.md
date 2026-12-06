[Econometrics: records](../README.md) / [`examples_ch24`](README.md)

### Example (Section 24.5 Example Quantile Shapes)

**Depends on:** Definition (24.2 median regression model), Definition 24.2, Definition (24.4 quantile regression function), Definition (24.4 linear quantile regression model)

**Statement.**
*[Figure 24.4: image not reproduced; see manuscript p. 796.]*
(a) Linear; (b) Parallel
Figure 24.4: Quantile Shapes

**Linear Quantile Functions**

The linear quantile regression model implies that the the quantile functions $q _ {\tau}(x)$ are linear in $x$. An example is shown in Figure 24.4(a). Here we plot linear quantile regression functions for $\tau=0.1,0.3,0.5$, 0.7, and 0.9. In this example the slopes are positive and increasing with $\tau$.

Linear quantile regressions are convenient as they are simple to estimate and report. Sometimes linearity can be induced by judicious choice of variable transformation. Compare the quantile regressions in Figure 24.2(a) and Figure 24.2(b). The quantile regression functions for the level of wages appear to be concave; in contrast the quantile regression functions for log wages are close to linear for education above 12 years.

**Parallel Quantile Functions**

Consider the model $Y=m(X)+e$ with $e$ independent of $X$. Let $z _ {\tau}$ be the $\tau^{th}$ quantile of $e$. In this case the conditional quantile function for $Y$ is $q _ {\tau}(x)=m(x)+z _ {\tau}$. This implies that the functions $q _ {\tau _ {1}}(x)$ and $q _ {\tau _ {2}}(x)$ are parallel so all of the quantile regression functions are mutually parallel.

An example is shown in Figure 24.4(b). Here we plot a set of quantile regression functions which are mutually parallel.

In this context - when $e$ is independent of $X$ and/or the quantile regression functions are parallel - there is little gained by quantile regression analysis relative to mean regression or median regression. The models have the same slope coefficients and only differ by their intercepts. Furthermore, a regression with $e$ independent of $X$ is a homoskedastic regression. Thus parallel quantile functions is indicative of conditional homoskedasticity.

Once again examine the quantile regression functions for log wages displayed in Figure 24.2(b). These functions are visually close to parallel shifts of one another. Thus it appears that the log(wage) regression is close to a homoskedastic regression and slope coefficients should be relatively robust to estimation by least squares, LAD, or quantile regression. This is a strong motivation for applying the logarithmic transformation for a wage regression.

**Coefficient Heterogeneity**

Consider the process $Y=\eta^{\prime} X$ where $\eta \sim \mathrm{N}(\beta, \Sigma)$ is independent of $X$. We described this earlier as a random coefficient model, as the coefficients $\eta$ are specific to the individual. In this setting the conditional distribution of $Y$ given $X=x$ is $\mathrm{N}\left(x^{\prime} \beta, x^{\prime} \Sigma x\right)$ so the conditional quantile functions are $q _ {\tau}(x)=$ $x^{\prime} \beta+z _ {\tau} \sqrt{x^{\prime} \Sigma x}$ where $z _ {\tau}$ is the $\tau^{t h}$ quantile of $\mathrm{N}(0,1)$. These quantile functions are parabolic.

**Note (addendum).** Mathematical completion: Three mathematical clarifications sharpen the three sub-examples: (1) *Convexity vs concavity of level wage quantiles*: In the first subsection, the prose calls the level wage quantile functions in Figure 24.2(a) \"concave\" (whereas Section 24.10 correctly calls them \"convex\"): if $ℚ _ {\tau}[\log Y \mid X = x] = \alpha _ {\tau} + \beta x$ with ${\beta \gt 0}$, monotone equivariance gives $q _ {\tau}(x) = \exp(\alpha _ {\tau} + \beta x)$ with $\frac{d^{2}}{dx^{2}}q _ {\tau}(x) = \beta^{2}\exp(\alpha _ {\tau} + \beta x) \gt 0$, which is strictly *convex*. (2) *Parallel quantiles and homoskedasticity*: When $Y = m(X) + e$ with $e \perp X$, $ℙ[m(X) + e \le m(x) + z \mid X = x] = ℙ[e \le z]$ yields $q _ {\tau}(x) = m(x) + z _ {\tau}$; conditional homoskedasticity $\mathop{\mathrm{var}}\nolimits[Y \mid X = x] = \mathop{\mathrm{var}}\nolimits[e]$ additionally requires $𝔼[e^{2}] \lt \infty$, and conversely parallel quantiles $q _ {\tau}(x) = m(x) + z _ {\tau}$ imply $e \perp X$ when they hold for *all* $\tau \in (0, 1)$ (via $Y \mid X = x \stackrel{d}{=} m(x) + z _ {U}$, $U \sim \mathrm{Uniform}(0, 1){}$), whereas parallelism on a finite grid of $\tau$'s alone does not constrain extreme-tail variance. (3) *Random-coefficient geometry*: Given $\eta \sim \mathrm{N}(\beta, \Sigma) \perp X$ (${\Sigma \ge 0}$), `hansen_2022_probabilitystatistics :: Theorem 5.3` gives $Y \mid X = x \sim \mathrm{N}(x^{\prime}\beta, x^{\prime}\Sigma x)$ and $q _ {\tau}(x) = x^{\prime}\beta + z _ {\tau}\sqrt{x^{\prime}\Sigma x}$ ($z _ {\tau} = \Phi^{-1}(\tau){}$). For $X = (1, x _ {2})^{\prime}$ with ${\det\Sigma \gt 0}$, $(y - \beta _ {1} - \beta _ {2}x _ {2})^{2} = z _ {\tau}^{2}(\sigma _ {11} + 2\sigma _ {12}x _ {2} + \sigma _ {22}x _ {2}^{2})$ is a branch of a *hyperbola* (strictly convex for ${\tau \gt 0.5}$ since $\frac{d^{2}}{dx _ {2}^{2}}\sqrt{x^{\prime}\Sigma x} = (\det\Sigma)(x^{\prime}\Sigma x)^{-3/2} \gt 0$, linear at $\tau = 0.5$, strictly concave for ${\tau \lt 0.5}$, locally quadratic near $-\sigma _ {12}/\sigma _ {22}$ and asymptotically linear as $\vert x _ {2}\vert \to \infty$), rather than a literal parabola.

**Note.** Section 24.5 Example Quantile Shapes. Source passage: Ch_24/Ch_24.md, lines 264-286; manuscript p. 796-797.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
