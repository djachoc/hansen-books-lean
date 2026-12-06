<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch21.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 7 entries (7 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (21.2 Head Start application)

**Depends on:** Definition (21.2 sharp regression discontinuity design)

**Statement.**
It may be helpful to discuss a specific example. Ludwig and Miller (2007) used a sharp regression discontinuity design to evaluate a U.S. federal anti-poverty program called **Head Start**. Head Start was established in 1965 to provide preschool, health, and other social services to poor children age three to five and their families. Head Start funding was awarded to local municipalities through a competitive grant application. Due to a worry that poor regions may not apply at the same rate as well-funded regions, during the spring of 1965 the federal government provided grant-writing assistance to the 300 poorest counties in the United States. The 300 counties were selected based on the poverty rate as measured by the 1960 U.S. census.

As Ludwig and Miller document, the result was a surge in applications from the assisted counties with a resulting surge in program funding. 80\% of the 300 treated counties received Head Start support while only 43\% of the remaining counties received support. Thus it seems reasonable to conclude that these counties received a substantial exogenous increase in funding.

Ludwig and Miller were interested to see if this increase in Head Start funding led to measurable changes in outcomes. Their paper examined both mortality and education. We will focus exclusively on mortality. Specifically, they were interested in the impact on mortality for children in the age range 5-9, for deaths they coded as "Head Start Related" (for example, tuberculosis) meaning that a goal of the Head Start program was to reduce these events. They were also interested in the long-term effects of this intervention so focused on mortality rates in the 1973-1983 period which is eight to eighteen years after the grant-writing intervention. A subset of their data (assembled by Cattaneo, Titiunik, and Vazquez-Bare (2017)) is posted on the textbook website as LM2007.

To summarize, the question addressed by Ludwig and Miller was whether grant-writing assistance in 1965 to the 300 U.S. counties selected on a poverty index had a measurable effect on childhood mortality eight to eighteen years later in the same counties, relative to counties which did not receive the grant-writing assistance.

In this application the unit of measurement is a U.S. county. The outcome variable $Y$ is the county mortality rate in 1973-1983. The running variable $X$ is the county poverty rate (percentage of the population below the poverty line) in 1960. The cut-off $c$ is 59.1984. (The later is simply due to the fact that there were 300 counties with poverty rates equal or above this cut-off.)

**Note (addendum).** Mathematical completion: Two institutional features govern the formal RDD mapping in Ludwig and Miller (2007): first, because treatment $D _ {i} = \mathbb{1}\lbrace X _ {i} \ge 59.1984\rbrace$ is defined as federal *grant-writing assistance* rather than actual Head Start funding receipt $F _ {i} \in \lbrace0, 1\rbrace$ (which rose from $43{\char"25}$ to $80{\char"25}$), the sharp RDD estimand $\bar{\theta} = m(c+) - m(c-)$ identifies the intent-to-treat (ITT) effect of assistance at $c$, whereas estimating the causal effect of Head Start funding $F _ {i}$ itself requires scaling by the first-stage funding jump $p _ {F}(c+) - p _ {F}(c-)$ in a fuzzy RDD (`Definition (21.10 fuzzy regression discontinuity)`). Second, because $c = 59.1984$ was set as the ${300}$-th highest 1960 county poverty rate $X _ {(N-299:N)}$, in a superpopulation view the empirical cut-off fluctuates at rate $O _ {p}(N^{-1/2}) = o _ {p}(h)$ (since $Nh \to \infty$ and $h \to 0$ with $N h^{2}$ or $Nh \gg 1$), which is asymptotically negligible relative to the $(N h)^{-1/2}$ nonparametric boundary estimation rate.

**Note.** Section 21.2 Sharp Regression Discontinuity. Source passage: Ch_21/Ch_21.md, lines 19-27; manuscript p. 747.

**Note (references).** (1) Cattaneo, Matias D., Rocío Titiunik, and Gonzalo Vazquez-Bare (2017): “Comparing inference approaches for RD designs: A reexamination of the effect of head start on child mortality,” *Journal of Policy Analysis and Management*, 36, 643-681. · [DOI 10.1002/pam.21985](https://doi.org/10.1002/pam.21985) (2) Ludwig, Jens, and Douglas L. Miller (2007): “Does head start improve children’s life chances? Evidence from a regression discontinuity design,” *Quarterly Journal of Economics*, 122, 159-208. · [DOI 10.1162/qjec.122.1.159](https://doi.org/10.1162/qjec.122.1.159)

---

### Example (21.4 Head Start local linear CEF plot)

**Depends on:** Example (21.2 Head Start application), Definition (21.4 local linear sharp RDD estimator), Definition 19.2

**Statement.**
To illustrate, Figure 21.1(b) displays our estimates of the Ludwig-Miller (2007) Head Start RDD model for childhood mortality due to HS-related causes. We use a normalized ${ }^{2}$ Triangular kernel and a bandwidth of $h=8$. This bandwidth choice is described in Section 21.6. The x-axis is the 1960 poverty rate. The cut-off is $59.1984 {\char"25}$. Counties below the cut-off did not receive grant-writing assistance, counties above the cut-off received assistance. The mortality rate is on the y-axis (deaths per 100,000). The estimates show that the mortality rate is increasing in the poverty rate (nearly linear) with a substantial downward discontinuity at the 59.1984\% cut-off. The discontinuity is about 1.5 deaths per 100,000. The confidence bands indicate that the estimated CEFs have a fair amount of uncertainty at the boundaries. The CEF in the treated sample appears nonlinear and the confidence bands are very wide.

**Note (addendum).** Mathematical completion: Let $K _ {0}(v) = (1 - \vert v\vert)\mathbb{1}\lbrace\vert v\vert \le 1\rbrace$ be the $[-1, 1]$ Triangular kernel ($\mu _ {2}(K _ {0}) = \int _ {-1}^{1} v^{2}(1 - \vert v\vert)\thinspace dv = 1/6$) and $K(u) = \frac{1}{\sqrt{6}}(1 - \frac{\vert u\vert}{\sqrt{6}})\mathbb{1}\lbrace\vert u\vert \le \sqrt{6}\rbrace$ its unit-variance normalization (`Definition (19.3 common normalized second-order kernels)`). For any $h \gt 0$ and $h _ {0} := \sqrt{6}\thinspace h$, $K((X _ {i} - x)/h) = \frac{1}{\sqrt{6}}K _ {0}((X _ {i} - x)/h _ {0})$, and the constant factor $1/\sqrt{6}$ cancels identically in both the local linear WLS estimator (`Definition (21.4 local linear sharp RDD estimator)`) and the sandwich covariance matrices (`Definition (21.5 asymptotic variance estimator and standard error for sharp RDD)`), making $h = 8$ with $K$ algebraically identical to $h _ {0} = 8\sqrt{6} \approx 19.5959$ (rounded to ${19.6}$, active window $[39.60, 78.79]$ around $c = 59.1984$) with $K _ {0}$ (compare `hansen_2022_probabilitystatistics :: Result (17.3 rescaling kernels and observations)`). At the cut-off boundary, replacing interior roughness $R _ {K} = \sqrt{6}/9 \approx 0.2722$ (`Theorem 19.2`) by projected boundary roughness $R _ {K}^{\ast} = 4\sqrt{6}/5 \approx 1.9596$ (`Theorem 19.6`) inflates asymptotic variance by $R _ {K}^{\ast}/R _ {K} = 36/5 = 7.2$ (standard-error factor $\sqrt{7.2} \approx 2.683$), which—together with smaller right-tail poverty density $f(x)$ for $x \ge 59.1984$—explains the wide boundary confidence bands.

**Note.** Footnote 2 notes that the Triangular kernel is normalized to unit variance, so bandwidth $h=8$ corresponds to $h=19.6$ for a Triangular kernel scaled to $[-1, 1]$. Section 21.4 Estimation. Source passage: Ch_21/Ch_21.md, lines 102-102; manuscript p. 750.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Ludwig, Jens and Douglas L. Miller (2007): “Does Head Start improve children's life chances? Evidence from a regression discontinuity design,” *Quarterly Journal of Economics*, 122, 159-208. · [DOI 10.1162/qjec.122.1.159](https://doi.org/10.1162/qjec.122.1.159) (3) Ludwig, Jens, and Douglas L. Miller (2007): “Does head start improve children’s life chances? Evidence from a regression discontinuity design,” *Quarterly Journal of Economics*, 122, 159-208. · [DOI 10.1162/qjec.122.1.159](https://doi.org/10.1162/qjec.122.1.159)

---

### Example (21.5 Head Start baseline RDD estimate)

**Depends on:** Example (21.2 Head Start application), Example (21.4 Head Start local linear CEF plot), Definition (21.5 asymptotic variance estimator and standard error for sharp RDD)

**Statement.**
Table 21.1: RDD Estimates of the Effect of Head Start Assistance on Childhood Mortality
| &nbsp; | Baseline | Covariates |
| :--- | :---: | :---: |
| $\widehat{\theta}$ | -1.51 | -1.56 |
| $s(\widehat{\theta})$ | (0.71) | (0.71) |
| \% Black | &nbsp; | 0.027 |
| $s\left(\widehat{\beta} _ {1}\right)$ | &nbsp; | (0.007) |
| \% Urban | &nbsp; | -0.0094 |
| $s\left(\widehat{\beta} _ {2}\right)$ | &nbsp; | (0.0046) |

To illustrate, Table 21.1 presents the RDD estimate of the Head Start treatment effect (the effect of grant-writing assistance on a county with poverty rate at the policy cut-off). This equals the vertical distance between the estimated CEFs from Figure 21.1(b). The point estimate is -1.51 with a standard error of 0.71. The t-statistic for a test of no effect has a p-value of 3\%, consistent with statistical significance at conventional levels. The estimated policy impact is large. It states that federal grant-writing assistance, and the resulting surge in spending on the Head Start program, led to a long-term decrease in targeted mortality by about 1.5 children per 100,000. Given that the estimated untreated mortality rate is 3.3 children per 100,000 at the cut-off this is a near 50\% decrease in the mortality rate.

**Note (addendum).** Mathematical completion: From $\widehat{\theta} = -1.51$ and $s(\widehat{\theta}) = 0.71$, the Wald $t$-ratio for $ℍ _ {0} : \bar{\theta} = 0$ is $T = -1.51/0.71 \approx -2.1268$, giving two-sided normal $p$-value $2(1 - \Phi(\vert T\vert)) \approx 0.0334$ ($\approx 3{\char"25}$). For the reported relative mortality reduction $\widehat{\theta}/\widehat{m}(c-) \approx -1.51/3.3 \approx -45.8{\char"25}$ (requiring $m(c-) \gt 0$), note that because $\widehat{m}(c+)$ and $\widehat{m}(c-)$ are asymptotically independent across the cut-off (`Result (21.5 asymptotic bias and variance of sharp RDD estimator)`), the Delta Method (`Theorem 6.8`) gives $\mathop{\mathrm{avar}}\nolimits(\widehat{\theta}/\widehat{m}(c-)) = \frac{\mathop{\mathrm{avar}}\nolimits(\widehat{m}(c+))}{m(c-)^{2}} + \frac{m(c+)^{2}\mathop{\mathrm{avar}}\nolimits(\widehat{m}(c-))}{m(c-)^{4}}$ rather than $s(\widehat{\theta})^{2}/m(c-)^{2}$, and asymptotic validity of the $p$-value at $h = 8$ relies on smoothing bias $\frac{h^{2}\sigma _ {K^{\ast}}^{2}}{2}(m^{\prime\prime}(c+) - m^{\prime\prime}(c-))$ being negligible relative to $s(\widehat{\theta})$.

**Note.** Table 21.1 also reports the Covariates column discussed in Section 21.7. Section 21.5 Inference. Source passage: Ch_21/Ch_21.md, lines 142-150, 153-153; manuscript p. 751.

---

### Example (21.6 Head Start bandwidth selection)

**Depends on:** Example (21.2 Head Start application), Definition (21.6 modified Fan-Gijbels ROT bandwidth)

**Statement.**
We illustrate using the Ludwig-Miller (2007) Head Start application. We calculated the modified Fan-Gijbels ROT using $q=2,3$, and 4, obtaining bandwidths of $h _ {\text {rot }}(q=2)=24.6, h _ {\text {rot }}(q=3)=11.0$, and $h _ {\text {rot }}(q=4)=5.2$. These results are sensitive to the choice of polynomial. Examining these polynomial regressions we see that the third and fourth coefficient estimates have large standard errors so are noisy. We next evalulated the cross-validation criterion on the region [1,30] (not shown). We found that the CV criterion is monotonically decreasing with $h$, though quite flat for $h \geq 20$. Essentially the CV criterion recommends an infinite bandwidth which means using all observations equally weighted. Since we want a bandwidth which is smaller than AMSE-optimal, we lean towards smaller bandwidths and take a rough average of the ROT bandwidths with $q=3$ and $q=4$ to obtain $h=8$. This is the bandwidth used in the empirical results shown in this chapter.

Larger bandwidths result in flatter (more linear) estimated conditional mean functions and a smaller estimated Head Start effect. Smaller bandwidths result in more curvature in the estimated conditional mean functions, in particular for the section above the cut-off.

**Note (addendum).** Mathematical completion: Evaluating $\mathop{\mathrm{CV}}\nolimits(h)$ on $[\xi _ {1}, \xi _ {2}] = [1, 30]$ restricts entirely to untreated counties well below $c = 59.1984$, where Figure 21.1(b) indicates $m _ {0}(x)$ is nearly affine ($m _ {0}^{\prime\prime}(x) \approx 0$): by `Theorem 19.7` and (19.5), when $\bar{B} = \int _ {\xi _ {1}}^{\xi _ {2}}(\frac{1}{2}m _ {0}^{\prime\prime}(x))^{2}f(x)\thinspace dx \approx 0$, $𝔼[\mathop{\mathrm{CV}}\nolimits(h)] - \bar{\sigma}^{2} \approx \frac{R _ {K}\bar{\sigma}^{2}}{(n - 1)h}$ is strictly decreasing in $h$, explaining why $\mathop{\mathrm{CV}}\nolimits(h)$ decreases monotonically toward $h _ {\mathrm{cv}} = \infty$ (full-sample linear OLS). Conversely, in the Fan–Gijbels ROT denominator $\widehat{B} = n^{-1}\sum _ {i=1}^{n}(\frac{1}{2}\widehat{m}^{\prime\prime}(X _ {i}))^{2}\mathbb{1}\lbrace\xi _ {1} \le X _ {i} \le \xi _ {2}\rbrace$, noisy higher-order OLS coefficients $(\widehat{\beta} _ {3}, \widehat{\beta} _ {4})$ inflate $𝔼[\widehat{B}] = B + n^{-1}\sum _ {i}\frac{1}{4}𝔼[\mathop{\mathrm{var}}\nolimits(\widehat{m}^{\prime\prime}(X _ {i}) \mid 𝑿)]\mathbb{1}\lbrace\xi _ {1} \le X _ {i} \le \xi _ {2}\rbrace \gt B$, mechanically shrinking $h _ {\mathrm{rot}} \propto \widehat{B}^{-1/5}$ from ${24.6}$ ($q = 2$) to ${5.2}$ ($q = 4$). Note that first-order validity of `Result (21.5 asymptotic bias and variance of sharp RDD estimator)` with a data-driven bandwidth $\widehat{h} _ {n}$ requires $\widehat{h} _ {n}/h _ {n} \xrightarrow{p} 1$ for a deterministic sequence $h _ {n}$ (Imbens and Kalyanaraman (2012, Theorem 2)).

**Note.** Section 21.6 Bandwidth Selection. Source passage: Ch_21/Ch_21.md, lines 195-197; manuscript p. 753.

**Note (references).** (1) Imbens, Guido W., and Karthik Kalyanaraman (2012): “Optimal bandwidth choice for the regression discontinuity estimator,” *Review of Economic Studies*, 79, 933-959. · [DOI 10.1093/restud/rdr043](https://doi.org/10.1093/restud/rdr043) (2) Ludwig, Jens and Douglas L. Miller (2007): “Does Head Start improve children's life chances? Evidence from a regression discontinuity design,” *Quarterly Journal of Economics*, 122, 159-208. · [DOI 10.1162/qjec.122.1.159](https://doi.org/10.1162/qjec.122.1.159) (3) Ludwig, Jens, and Douglas L. Miller (2007): “Does head start improve children’s life chances? Evidence from a regression discontinuity design,” *Quarterly Journal of Economics*, 122, 159-208. · [DOI 10.1162/qjec.122.1.159](https://doi.org/10.1162/qjec.122.1.159)

---

### Example (21.7 Head Start RDD with covariates)

**Depends on:** Example (21.2 Head Start application), Example (21.5 Head Start baseline RDD estimate), Procedure (21.7 Robinson estimator for RDD with covariates)

**Statement.**
To illustrate, we augment the Ludwig-Miller Head Start estimates with two covariates: the county-level Black population percentage, and the county-level urban population percentage. These variables can be viewed as proxies for income. We estimate the model using the Robinson estimator. The estimated nonlinear function $m(x)$ is displayed in Figure 21.2(a), the coefficient estimates in Table 21.1.

Comparing Figure 21.2(a) with Figure 21.1(b) it appears that the estimated conditional ATE (the treatment effect of the policy) is about the same but the shape of $m(x)$ is different. With the covariates included $m(x)$ is considerably flatter. Examining Table 21.1 we can see that the estimated treatment effect is nearly the same as in the baseline model without covariates. We also see that the coefficient on the Black percentage is positive and that on the urban percentage is negative, consistent with the view that these are serving as proxies for income.

**Note (addendum).** Mathematical completion: Both empirical patterns follow from `Definition (21.7 partially linear RDD model with covariates)` and `Theorem 2.2`: the baseline regression without covariates estimates the marginal CEF $𝔼[Y \mid X = x] = m _ {0}(x)\mathbb{1}\lbrace x \lt c\rbrace + m _ {1}(x)\mathbb{1}\lbrace x \ge c\rbrace + \beta _ {1}g _ {1}(x) + \beta _ {2}g _ {2}(x)$, where $g _ {1}(x) = 𝔼[{\char"25}\mathrm{Black} \mid X = x]$ increases with poverty $x$ ($\widehat{\beta} _ {1} = 0.027 \gt 0$) and $g _ {2}(x) = 𝔼[{\char"25}\mathrm{Urban} \mid X = x]$ decreases with poverty $x$ ($\widehat{\beta} _ {2} = -0.0094 \lt 0$). Because $\beta _ {1}g _ {1}^{\prime}(x) + \beta _ {2}g _ {2}^{\prime}(x) \gt 0$, netting out $\widehat{\beta}^{\prime}Z _ {i}$ flattens the partial slope $m _ {d}^{\prime}(x)$ away from $c$, whereas continuity of $g _ {1}, g _ {2}$ across $c = 59.1984$ makes $\beta^{\prime}(g(c+) - g(c-)) = 0$, leaving $\widehat{\theta}$ nearly unchanged ($-1.51$ vs $-1.56$). Meanwhile, by `Procedure (21.7 Robinson estimator for RDD with covariates)`, $s(\widehat{\theta})$ remains ${0.71}$ because $\beta^{\prime}\mathop{\mathrm{var}}\nolimits(Z \mid X = c)\beta$ accounts for only a small fraction of total conditional mortality variance $\mathop{\mathrm{var}}\nolimits(Y \mid X = c\pm)$.

**Note.** Section 21.7 RDD with Covariates. Source passage: Ch_21/Ch_21.md, lines 232-234; manuscript p. 754.

---

### Example (21.8 Head Start simple RDD regression)

**Depends on:** Example (21.2 Head Start application), Example (21.5 Head Start baseline RDD estimate), Definition (21.8 simple rectangular-kernel RDD estimator)

**Statement.**
To illustrate, take the Head Start sample. For the normalized Triangular kernel we had used a bandwidth of $h=8$. This is consistent with a bandwidth of $h=8 \sqrt{3} \simeq 13.8$ for the unnormalized Rectangular kernel. We took the subsample of 482 with poverty rates in the interval $59.1984 \pm 13.8=[45.4,72.0]$ and estimated equation (21.4) by least squares. The estimates are

$$
    \widehat{Y}=\underset{(9.13)}{-3.11}+\underset{(0.17)}{0.11} X+\underset{(0.23)}{0.18}(X-59.2) D-\underset{(1.06)}{2.20} D . \qquad (21.5)
$$

The point estimate -2.2 of the conditional ATE is larger than those reported in Table 21.1 but within sampling variation. The standard error for the effect is also larger, consistent with our expectation that the rectangular kernel estimator is less accurate.

**Referenced equations:**

$$
    Y=\beta _ {0}+\beta _ {1} X+\beta _ {3}(X-c) D+\theta D+e \qquad (21.4)
$$

**Note (printed slip).** The subsample interval calculation prints $59.1984 \pm 13.8=[45.4,72.0]$; read $[45.4,73.0]$ since ${59.1984} + 13.8 = 72.9984$.

**Note (addendum).** Mathematical completion: Matching the normalized bandwidth $h = 8$ to the unnormalized Rectangular kernel $K _ {0}(v) = \frac{1}{2}\mathbb{1}\lbrace\vert v\vert \le 1\rbrace$ (`Definition (19.3 common normalized second-order kernels)`, $\sigma _ {0} = 1/\sqrt{3}$) gives $h _ {0} = 8\sqrt{3} \approx 13.8564$ (rounded to ${13.8}$; note also that (21.5) prints $(X - 59.2)D$, whereas exact algebraic equivalence with (21.2) requires centering at the exact cut-off $c = 59.1984$, a shift of $0.0016\widehat{\beta} _ {3} \approx 0.0003$). While the Rectangular kernel loses only $(\vert\sigma _ {K^{\ast},\mathrm{rect}}^{2}\vert R _ {K,\mathrm{rect}}^{\ast2})^{1/5}/(\vert\sigma _ {K^{\ast},\mathrm{tri}}^{2}\vert R _ {K,\mathrm{tri}}^{\ast2})^{1/5} - 1 = (125/108)^{1/5} - 1 \approx 3.0{\char"25}$ in theoretical root AMSE at each kernel's *own* AMSE-optimal bandwidth, equalizing unit-variance bandwidths at $h = 8$ gives a larger boundary asymptotic variance ratio $R _ {K,\mathrm{rect}}^{\ast}/R _ {K,\mathrm{tri}}^{\ast} = (4/\sqrt{3})/(4\sqrt{6}/5) = 5\sqrt{2}/6 \approx 1.1785$ ($\approx +8.6{\char"25}$ in asymptotic SE), and uniform weighting additionally exposes $s(\widehat{\theta}) = 1.06$ (vs ${0.71}$) to high-variance counties near the window endpoints that receive near-zero Triangular weight.

**Note.** Section 21.8 A Simple RDD Estimator. Source passage: Ch_21/Ch_21.md, lines 249-255; manuscript p. 755.

---

### Example (21.9 Head Start running-variable histogram)

**Depends on:** Example (21.2 Head Start application)

**Statement.**
In the Head Start example it is not credible that the running variable was manipulated by the individual counties because it was constructed from the 1960 census by a federal agency in 1965. Never-the-less we can examine the evidence. In Figure 21.2(b) we display a histogram of frequency counts for the running variable (county poverty rate), with bins of width 2, constructed so that one of the bin endpoints falls exactly at the cut-off (the solid line). The histogram appears to be continuously decreasing throughout its support. In particular there is no visual evidence of bunching around the cut-off.

**Note (addendum).** Mathematical completion: Aligning bin boundaries with $c$ is essential because any bin $[a, a + w)$ straddling $c = a + \lambda w$ ($\lambda \in (0, 1){}$) has expected histogram height $w^{-1}\int _ {a}^{a+w} f(x)\thinspace dx = \lambda f(c-) + (1 - \lambda)f(c+) + O(w)$ (`hansen_2022_probabilitystatistics :: Definition (17.2 histogram density estimator)`), smoothing away a jump $f(c+) \ne f(c-)$. Conversely, when $f$ is strictly decreasing across $c$ ($f^{\prime}(c) \lt 0$), even under true continuity $f(c+) = f(c-) = f(c)$ the two adjacent cut-off-aligned bins $[c - w, c)$ and $[c, c + w)$ of fixed width $w = 2$ have expectations $f(c) - \frac{w}{2}f^{\prime}(c) + O(w^{2})$ and $f(c) + \frac{w}{2}f^{\prime}(c) + O(w^{2})$ differing by $-wf^{\prime}(c) + O(w^{2}) \gt 0$, which is why formal inference in `Definition (21.9 McCrary density discontinuity test)` uses local linear slope adjustment as $w \to 0$ rather than a raw two-bin comparison.

**Note.** Section 21.9 Density Discontinuity Test. Source passage: Ch_21/Ch_21.md, lines 265-265; manuscript p. 755.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
