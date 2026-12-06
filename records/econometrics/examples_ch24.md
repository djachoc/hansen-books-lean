<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch24.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 6 entries (6 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (24.4 CPS wage quantiles)

**Depends on:** Definition 24.1, Definition (24.4 quantile and quantile operator)

**Statement.**
As an example, take the distribution of wages from the CPS dataset. The median wage is &#8203;\$21.14. This tells us the "typical" wage rate but not the range of typical values. The 0.2 quantile is &#8203;\$11.65 and the 0.8 quantile is &#8203;\$31.25. This shows us that 20\% of wage earners had wages of &#8203;\$11.65 or below and 20\% had wages of &#8203;\$31.25 and above.

We are also interested in the quantiles of conditional distributions. Continuing the above example, consider the distribution of wages among men and women. The 0.2, 0.5, and 0.8 quantiles are displayed in Table 24.1. We see that the differences between men's and women's wages are increasing by quantile.

Table 24.1: Quantiles of Wage Distribution
| &nbsp; | $q _ {.2}$ | $q _ {.5}$ | $q _ {.8}$ |
| :--- | :--- | :--- | :--- |
| All | &#8203;\$11.65 | &#8203;\$19.23 | &#8203;\$31.25 |
| Men | &#8203;\$12.82 | &#8203;\$21.14 | &#8203;\$35.90 |
| Women | &#8203;\$10.58 | &#8203;\$16.83 | &#8203;\$26.44 |

**Note (printed slip).** The opening paragraph prints "The median wage is &#8203;\$21.14" for the overall CPS wage distribution alongside the 0.2 and 0.8 quantiles (&#8203;\$11.65 and &#8203;\$31.25); in Table 24.1 (and Section 24.2), &#8203;\$19.23 is the overall median wage while &#8203;\$21.14 is the median wage for men.

**Note (addendum).** Mathematical completion: In Table 24.1, the male–female wage gap increases strictly across ${\tau \in \lbrace0.2, 0.5, 0.8\rbrace}$ both in levels (${\char"24}12.82 - {\char"24}10.58 = {\char"24}2.24$, ${\char"24}21.14 - {\char"24}16.83 = {\char"24}4.31$, ${\char"24}35.90 - {\char"24}26.44 = {\char"24}9.46$; note Section 24.2 reports ${\char"24}21.15$ vs Table 24.1's ${\char"24}21.14$ for men's median due to rounding) and in proportional log terms ($\log(12.82/10.58) \approx 0.192 \lt \log(21.14/16.83) \approx 0.228 \lt \log(35.90/26.44) \approx 0.306$). Because empirical CPS hourly wages exhibit rounding/heaping ties, the sample quantiles $\widehat{q} _ {\tau}$ rigorously satisfy the weak inequalities $n^{-1}\sum _ {i=1}^{n}\mathbb{1}\lbrace Y _ {i} \le \widehat{q} _ {0.2}\rbrace \ge 0.20$ and $n^{-1}\sum _ {i=1}^{n}\mathbb{1}\lbrace Y _ {i} \ge \widehat{q} _ {0.8}\rbrace \ge 0.20$ (`hansen_2022_probabilitystatistics :: Theorem 11.6`), with exact $20{\char"25}$ shares holding only up to $O(n^{-1})$ discretization and tie mass.

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 149-158; manuscript p. 792-793.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (24.4 CPS wage quantile regressions)

**Depends on:** Definition 24.2, Definition (24.4 quantile regression function), Result (24.4 monotone equivariance of conditional quantiles)

**Statement.**
*[Figure 24.2: image not reproduced; see manuscript p. 793.]*
(a) Wage Quantile Regression; (b) Log Wage Quantile Regression
Figure 24.2: Quantile Regressions

To illustrate we display in Figure 24.2(a) the conditional quantile function of U.S. wages ${ }^{2}$ as a function of education, for $\tau=0.1,0.3,0.5,0.7$, and 0.9 . The five lines plotted are the quantile regression functions $q _ {\tau}(x)$ with wage on the $y$-axis and education on the $x$-axis. For each level of education the conditional quantiles $q _ {\tau}(x)$ are strictly ranked in $\tau$, though for low levels of education they are close to one another. The five quantile regression functions are (generally) increasing in education, though not monotonically. The quantile regression functions also spread out as education increases; thus the gap between the quantiles increases with education. These quantile regression functions provide a summary of the conditional distribution of wages given education.

For example, the quantile regression of log wages on education is the logarithm of the quantile regression of wages on eduction. This is displayed in Figure 24.2(b). Interestingly, the quantile regression functions of log wages are roughly parallel with one another and are roughly linear in education for levels above 12 years.

**Note (printed slip).** Footnote 2 ("Calculated using the full cps90mar dataset.") prints "cps90mar"; read "cps09mar", the March 2009 CPS dataset used throughout the book and in Section 24.10 for the linear approximations to Figure 24.2(a).

**Note (addendum).** Mathematical completion: At the population level, $ℚ _ {\tau}[\log Y \mid X = x] = \log(ℚ _ {\tau}[Y \mid X = x])$ holds by `Result (24.4 monotone equivariance of conditional quantiles)` provided $ℙ[Y \gt 0 \mid X = x] = 1$ (since $\phi(y) = \log y$ is continuous and strictly increasing on $(0, \infty){}$). In finite samples, exact equivariance $\widehat{q} _ {\tau}^{\log Y}(x) = \log\widehat{q} _ {\tau}^{Y}(x)$ holds in Figure 24.2 because education takes finitely many discrete values and the nonparametric specification is fully *saturated* (computing separate univariate sample quantiles within each education cell); by contrast, for a restricted linear specification $X _ {i}^{\prime}\widehat{\beta} _ {\tau}$ (as in Section 24.10), $\mathop{\mathrm{argmin}}\nolimits _ {\beta}\sum _ {i=1}^{n}\rho _ {\tau}(\log Y _ {i} - X _ {i}^{\prime}\beta)$ does *not* equal $\log(X _ {i}^{\prime}\widehat{\beta} _ {\tau}^{Y})$ because $x \mapsto \log(x^{\prime}\beta)$ is nonlinear.

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 167-171, 174-174; manuscript p. 793-794.

---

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

---

### Example (24.9 school tracking quantile regressions)

**Depends on:** Definition (24.6 quantile regression estimator), Definition (24.9 cluster-robust quantile regression covariance estimator)

**Statement.**
We illustrate the application of clustered quantile regression using the Duflo, Dupas, and Kremer (2011) school tracking application. (See Section 4.21.) Recall, the question was whether or not tracking (separating students into classrooms based on an initial test) influenced average end-of-year scores. We repeat the analysis using quantile regression. Parameter estimates and bootstrap standard errors (calculated by clustered bootstrap using 10,000 replications, clustered by school) are reported in Table 24.2.

The results are mixed. The point estimates suggest that there is a stronger effect of tracking at higher quantiles than lower quantiles. This is consistent with the premise that tracking affects students heterogeneously, has no negative effects, and has the greatest impact on the upper end. The standard errors and confidence intervals, however, are also larger for the higher quantiles, such that the quantile regression coefficients at high quantiles are imprecisely estimated. Using the t test, two of the five slope coefficients are (borderline) statistically significant at the 5\% level and one at the 10\% level. In apparant contradiction, all five of the 95\% BC percentile intervals include 0. Overall the evidence that tracking affects student performance is weak.

Table 24.2: Quantile Regressions of Student Testscores on Tracking
| &nbsp; | $\tau=0.1$ | $\tau=0.3$ | $\tau=0.5$ | $\tau=0.7$ | $\tau=0.9$ |
| :--- | :--- | :--- | :--- | :--- | :--- |
| tracking | 0.069 | 0.136 | 0.125 | 0.185 | 0.151 |
| bootstrap standard error | (0.045) | (0.069) | (0.074) | (0.127) | (0.126) |
| 95\% confidence interval | [-0.02,.15] | [-0.01,.27] | [-0.01,.28] | [-0.06,.44] | [-0.11,.40] |

**Note (addendum).** Mathematical completion: Forming the two-sided $t$-ratios $\widehat{\beta} _ {\tau}/\mathop{\mathrm{se}}\nolimits _ {\mathrm{boot}}(\widehat{\beta} _ {\tau})$ directly from Table 24.2 gives ${0.069}/0.045 = 1.533$ ($p = 0.125$), ${0.136}/0.069 = 1.971$ ($p = 0.049$), ${0.125}/0.074 = 1.689$ ($p = 0.091$), ${0.185}/0.127 = 1.457$ ($p = 0.145$), and ${0.151}/0.126 = 1.198$ ($p = 0.231$); thus under the reported clustered bootstrap standard errors and two-sided normal critical values (${1.96}$ and ${1.645}$), *one* slope ($\tau = 0.3$) is borderline significant at the $5{\char"25}$ level and *one* ($\tau = 0.5$) at the $10{\char"25}$ level (the prose's \"two at $5{\char"25}$ and one at $10{\char"25}$\" would correspond either to one-sided cutoffs ${1.645}$ for ${\tau \in \lbrace0.3, 0.5\rbrace}$ and ${1.282}$ for ${\tau \in \lbrace0.1, 0.7\rbrace}$ or to unclustered analytic standard errors). Because `tracking` ${\in \lbrace0, 1\rbrace}$ is binary with no additional covariates, each slope estimate $\widehat{\beta} _ {\tau} = \widehat{q} _ {\tau}^{(1)} - \widehat{q} _ {\tau}^{(0)}$ is the exact difference of treated and control sample $\tau$-quantiles, whose clustered bootstrap distribution over school-level resamples can be skewed and non-smooth; at $\tau = 0.3$, the symmetric normal interval $0.136 \pm 1.96(0.069) = [0.001, 0.271]$ barely excludes ${0}$, whereas bias-correction and skewness shift the $95{\char"25}$ BC percentile interval to $[-0.01, 0.27]$.

**Note.** Section 24.9 Clustered Dependence. Source passage: Ch_24/Ch_24.md, lines 435-444; manuscript p. 801.

**Note (references).** (1) Duflo, Esther, Pascaline Dupas, and Michael Kremer (2011): “Peer effects, teacher incentives, and the impact of tracking: Evidence from a randomized evaluation in Kenya,” *American Economic Review*, 101, 1739-1774. · [DOI 10.1257/aer.101.5.1739](https://doi.org/10.1257/aer.101.5.1739)

---

### Example (24.10 CPS wage quantile crossings)

**Depends on:** Definition (24.4 linear quantile regression model), Definition (24.6 quantile regression estimator), Example (24.4 CPS wage quantile regressions)

**Statement.**
To illustrate examine Figure 24.5(a). This shows estimated linear quantile regressions of wage on education in the full cps09mar data set. These are linear projection approximations to the plots in Figure 24.2(a). Since the actual quantile regression functions are convex the estimated linear models cross one another at low education levels. This is the quantile regression crossing phenomenon.

When quantile regressions cross one another there are several possible remedies.

First, you could re-specify the model. In the example of Figure 24.5(a) the problem arises in part because the true quantile regression functions are convex and poorly approximated by linear functions. In this example we know that an improved approximation is obtained through a logarithmic transformation for wages. After a log transformation the quantile regression functions are much better approximated by linearity. Indeed, such estimates (obtained by quantile regression of log wages on education, and then applying the exponential transformation to return to the original units) are displayed in Figure 24.5(b). These functions are smooth approximations and are strictly monotonic in $\tau$. Problem solved.

*[Figure 24.5: image not reproduced; see manuscript p. 802.]*
(a) Linear Model; (b) Logarithmic Model
Figure 24.5: Quantile Crossings

While the logarithmic/exponential transformation works well for a wage regression, it is not a generic solution. If the underlying quantile regressions are non-linear in $X$, an improved approximation (and possible elimination of the quantile crossing) may be obtained by a nonlinear or simple series approximation. A visual examination of Figure 24.2(a) suggests that the functions may be piecewise linear with a kink at 11 years of education. This suggests a linear spline with a single knot at $x=11$. The estimates from fitting this model (not displayed) are strictly monotonic in $\tau$. Problem solved.

A second approach is to reassess the empirical task. Examining Figure 24.5(a) we see that the crossing phenomenon occurs at very low levels of education (4 years) for which there are very few observations. This may not be viewed as an empirical interesting region. A solution is to truncate the data to eliminate observations with low education levels.

A third approach is to constrain the estimated functions to satisfy monotonicity. Examine Figure 24.5(a). The five regression functions are increasing with increasing slopes and the support for $X$ is [0,20] so it is necessary and sufficient to constrain the five intercepts to be monotonically ranked. This can be imposed on this example by sequentially imposing cross-equation equality constraints. The R function rq has an option to impose parameter contraints. This approach may be feasible if the quantile crossing problem is mild.

A final approach is **rearrangement**. For each $x$ take the five estimated quantile regression functions as displayed in Figure 24.5(a) and rearrange the estimates so that they satisfy the monotonicity requirement. This does not alter the coefficient estimates, only the estimated quantile regressions. This approach is flexible and works in general contexts without the need for model re-specification. For details see Chernozhukov, Fernandez-Val, and Galichon (2010). The R package quantreg includes the option rearrange to implement their procedure.

Of these four approaches, my recommendation is to start with a careful and thoughtful re-specification of the model.

**Note (addendum).** Mathematical completion: Three analytical points clarify the remedies on $\mathop{\mathrm{supp}}\nolimits(X) = [0, 20]$: (1) *Log-exponential transformation*: Because $u \mapsto e^{u}$ is strictly increasing, $\exp(\widehat{\alpha} _ {\tau _ {1}} + \widehat{\gamma} _ {\tau _ {1}}x) \le \exp(\widehat{\alpha} _ {\tau _ {2}} + \widehat{\gamma} _ {\tau _ {2}}x) \iff \widehat{\alpha} _ {\tau _ {1}} + \widehat{\gamma} _ {\tau _ {1}}x \le \widehat{\alpha} _ {\tau _ {2}} + \widehat{\gamma} _ {\tau _ {2}}x$; thus exponentiating eliminates crossing on $[0, 20]$ not by algebraic invariance alone (if $\widehat{\gamma} _ {\tau _ {1}} \ne \widehat{\gamma} _ {\tau _ {2}}$, the log-scale lines still cross at $x^{\ast} = -(\widehat{\alpha} _ {\tau _ {2}} - \widehat{\alpha} _ {\tau _ {1}})/(\widehat{\gamma} _ {\tau _ {2}} - \widehat{\gamma} _ {\tau _ {1}}){}$), but because log-linearity makes the slopes $\widehat{\gamma} _ {\tau}$ nearly parallel so $x^{\ast} \notin [0, 20]$. (2) *Constrained estimation on* $[0, 20]$: An affine gap $\delta _ {j}(x) = (\alpha _ {\tau _ {j+1}} - \alpha _ {\tau _ {j}}) + (\gamma _ {\tau _ {j+1}} - \gamma _ {\tau _ {j}})x$ satisfies $\delta _ {j}(x) \ge 0$ for all $x \in [0, 20]$ if and only if *both* endpoint inequalities hold, $\alpha _ {\tau _ {j}} \le \alpha _ {\tau _ {j+1}}$ (at $x = 0$) and $\alpha _ {\tau _ {j}} + 20\gamma _ {\tau _ {j}} \le \alpha _ {\tau _ {j+1}} + 20\gamma _ {\tau _ {j+1}}$ (at $x = 20$); constraining intercepts alone suffices only if $\widetilde{\gamma} _ {\tau _ {j}} \le \widetilde{\gamma} _ {\tau _ {j+1}}$ continues to hold at the constrained optimum (Koenker (2005, Section 2.5); Bondell, Reich, and Wang (2010)). (3) *Monotone rearrangement*: Given an initial curve $u \mapsto \widehat{q} _ {u}(x)$ on $(0, 1)$, its monotone rearrangement is $\widehat{q} _ {\tau}^{\ast}(x) := \inf\bigl\lbrace y \in ℝ : \int _ {0}^{1}\mathbb{1}\lbrace\widehat{q} _ {u}(x) \le y\rbrace\thinspace du \ge \tau\bigr\rbrace$ (reducing on a finite grid $\tau _ {1} \lt \dots \lt \tau _ {M}$ to sorting $(\widehat{q} _ {\tau _ {1}}(x), \dots, \widehat{q} _ {\tau _ {M}}(x))$ into nondecreasing order at each $x$), which is nondecreasing in $\tau$ everywhere and weakly reduces $L^{p}(0, 1)$ estimation error $\Vert\widehat{q} _ {\cdot}^{\ast}(x) - q _ {\cdot}(x)\Vert _ {L^{p}(0,1)} \le \Vert\widehat{q} _ {\cdot}(x) - q _ {\cdot}(x)\Vert _ {L^{p}(0,1)}$ for all $p \in [1, \infty]$ (Chernozhukov, Fernández-Val, and Galichon (2010, Proposition 1)).

**Note.** Section 24.10 Quantile Crossings. Source passage: Ch_24/Ch_24.md, lines 453-471; manuscript p. 801-802.

**Note (references).** (1) Bondell, Howard D., Brian J. Reich, and Huixia Wang (2010): “Noncrossing quantile regression curve estimation,” *Biometrika*, 97, 825-838. · [DOI 10.1093/biomet/asq048](https://doi.org/10.1093/biomet/asq048) (2) Chernozhukov, Victor, Iván Fernández-Val, and Alfred Galichon (2010): “Quantile and Probability Curves Without Crossing,” *Econometrica*, 78, 1093-1125. · [DOI 10.3982/ECTA7880](https://doi.org/10.3982/ECTA7880) (3) Koenker, Roger (2005): *Quantile Regression*, Cambridge University Press. · [DOI 10.1017/cbo9780511754098](https://doi.org/10.1017/cbo9780511754098)

---

### Example (24.13 log wage experience profile for college-educated women)

**Depends on:** Definition (24.6 quantile regression estimator), Definition (24.13 series quantile regression approximation)

**Statement.**
To illustrate we revisit the nonparametric polynomial estimates of the experience profile for college-educated women earlier displayed in Figure 20.1. We estimate ${ }^{4}$ log wage quantile regressions on a $5^{t h}$-order polynomial in experience and display the estimates in Figure 24.6. There are two notable features. First, the $\tau=0.1$ quantile function peaks at a low level of experience (about 10 years) and then declines substantially with experience. This is likely an indicator of the wage-path of women on the low end of the pay scale. Second, even though this is in a logarithmic scale the gaps betwen the quantile functions substantially widen with experience. This means that heterogeneity in wages increases more than proportionately as experience increases.

**Note (addendum).** Mathematical completion: Assuming $ℙ[Y \gt 0 \mid X = x] = 1$, `Result (24.4 monotone equivariance of conditional quantiles)` gives $q _ {\tau}^{\log Y}(x) = \log q _ {\tau}^{Y}(x)$, so for $0 \lt \tau _ {1} \lt \tau _ {2} \lt 1$ the log-quantile gap equals the log quantile ratio: $q _ {\tau _ {2}}^{\log Y}(x) - q _ {\tau _ {1}}^{\log Y}(x) = \log\bigl(q _ {\tau _ {2}}^{Y}(x)/q _ {\tau _ {1}}^{Y}(x)\bigr)$. Under purely proportionate dispersion $Y = s(X)U$ ($s(x) \gt 0$, $U \gt 0$ independent of $X$), $\log Y = \log s(X) + \log U$ has constant log-quantile gaps $ℚ _ {\tau _ {2}}[\log U] - ℚ _ {\tau _ {1}}[\log U]$; hence a strictly increasing log-quantile gap in experience $x$ is mathematically equivalent to a strictly increasing relative quantile ratio $q _ {\tau _ {2}}^{Y}(x)/q _ {\tau _ {1}}^{Y}(x)$ (more-than-proportionate upper-tail dispersion).

**Note.** Footnote 4 notes that the sample consists of the $n=5199$ observations of women with a college degree (16 years of education); Figure 24.6 is on manuscript p. 806. Section 24.13 Nonparametric Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 565-565; manuscript p. 805.
