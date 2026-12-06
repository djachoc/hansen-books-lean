<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch15.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 7 entries (7 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (Section 15.13 Illustration)

**Depends on:** Definition (15.9 VAR least squares estimator), Definition (15.11 VAR covariance matrix estimators), Definition (15.12 Akaike information criterion for VAR lag selection)

**Statement.**
We estimate a three-variable system which is a simplified version of a model often used to study the impact of monetary policy. The three variables are quarterly from FRED-QD: real GDP growth rate $\left(100 \Delta \log \left(\mathit{GDP} _ {t}\right)\right)$, GDP inflation rate $\left(100 \Delta \log \left(P _ {t}\right)\right)$, and the Federal funds interest rate. VARs from lags 1 through 8 were estimated by least squares. The model with the smallest AIC is the VAR(6). The coefficient estimates and (homoskedastic) standard errors for the VAR(6) are reported in Table 15.1.

Examining the coefficients in the table we can see that GDP displays a moderate degree of serial correlation and shows a large response to the federal funds rate, especially at lags 2 and 3. Inflation also displays serial correlation, shows minimal response to GDP, and also has meaningful response to the federal funds rate. The federal funds rate has the strongest serial correlation. Overall, it is difficult to read too much meaning into the coefficient estimates due to the complexity of the interactions. Because of this difficulty it is typical to focus on other representations of the coefficient estimates such as impulse responses which we discuss in the upcoming sections.

Table 15.1: Vector Autoregression
| &nbsp; | GDP | INF | FF |
| :--- | :--- | :--- | :--- |
| $\mathit{GDP} _ {t-1}$ | 0.25 <br> (0.07) | 0.01 <br> (0.02) | 0.08 <br> (0.02) |
| $\mathit{GDP} _ {t-2}$ | 0.23 <br> (0.07) | -0.02 <br> (0.02) | 0.04 <br> (0.02) |
| $\mathit{GDP} _ {t-3}$ | 0.00 <br> (0.07) | 0.03 <br> (0.02) | 0.01 <br> (0.02) |
| $\mathit{GDP} _ {t-4}$ | 0.14 <br> (0.07) | 0.04 <br> (0.02) | -0.02 <br> (0.02) |
| $\mathit{GDP} _ {t-5}$ | -0.02 <br> (0.07) | -0.03 <br> (0.02) | 0.04 <br> (0.02) |
| $\mathit{GDP} _ {t-6}$ | 0.05 <br> (0.06) | -0.00 <br> (0.02) | -0.01 <br> (0.02) |
| $\mathit{INF} _ {t-1}$ | 0.11 <br> (0.20) | 0.57 <br> (0.07) | 0.01 <br> (0.05) |
| $\mathit{INF} _ {t-2}$ | -0.17 <br> (0.23) | 0.10 <br> (0.08) | 0.17 <br> (0.06) |
| $\mathit{INF} _ {t-3}$ | 0.01 <br> (0.23) | 0.09 <br> (0.08) | -0.05 <br> (0.06) |
| $\mathit{INF} _ {t-4}$ | 0.16 <br> (0.23) | 0.14 <br> (0.08) | -0.05 <br> (0.06) |
| $\mathit{INF} _ {t-5}$ | 0.12 <br> (0.24) | -0.05 <br> (0.08) | -0.05 <br> (0.06) |
| $\mathit{INF} _ {t-6}$ | -0.14 <br> (0.21) | 0.10 <br> (0.07) | 0.09 <br> (0.05) |
| $F F _ {t-1}$ | 0.13 <br> (0.26) | 0.28 <br> (0.08) | 1.14 <br> (0.07) |
| $F F _ {t-2}$ | -1.50 <br> (0.38) | -0.27 <br> (0.12) | -0.53 <br> (0.10) |
| $F F _ {t-3}$ | 1.40 <br> (0.40) | 0.12 <br> (0.13) | 0.53 <br> (0.10) |
| $F F _ {t-4}$ | -0.57 <br> (0.41) | -0.13 <br> (0.13) | -0.28 <br> (0.11) |
| $F F _ {t-5}$ | 0.01 <br> (0.40) | 0.25 <br> (0.13) | 0.28 <br> (0.10) |
| $F F _ {t-6}$ | 0.47 <br> (0.26) | -0.27 <br> (0.08) | -0.24 <br> (0.07) |
| Intercept | 1.15 <br> (0.54) | 0.22 <br> (0.18) | -0.33 <br> (0.14) |

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{a}}^{0}=\widehat{\Sigma} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (15.9)
$$

**Note (addendum).** Mathematical completion: In this three-variable ($m = 3$) system, each equation of the $\mathop{\mathrm{VAR}}\nolimits(6)$ contains $m p + 1 = 19$ regressors (${18}$ lagged terms plus intercept), for $K(6) = m(6m + 1) = 57$ slope/intercept parameters (plus $m(m + 1)/2 = 6$ distinct elements in $\widehat{\Sigma}$), and valid AIC comparison across $p \in \lbrace1, \dots, 8\rbrace$ requires estimating all eight models over the identical post-lag-8 sample (`Definition (15.12 Akaike information criterion for VAR lag selection)`). Reading the three columns of Table 15.1 as the equations $(Y _ {1t}, Y _ {2t}, Y _ {3t}) = (\mathit{GDP} _ t, \mathit{INF} _ t, FF _ t)$, summing $\widehat{𝑨} _ 1 + \dots + \widehat{𝑨} _ 6$ yields $\widehat{𝑨}(1) = 𝑰 _ 3 - \sum _ {\ell=1}^6 \widehat{𝑨} _ {\ell}$ with rows $(0.35, -0.09, 0.06)$, $(-0.03, 0.05, 0.02)$, and $(-0.14, -0.12, 0.10)$ ($\det\widehat{𝑨}(1) = 0.00406 \ne 0$), and the ${18 \times 18}$ estimated companion matrix $\widehat{𝑭}$ (`Theorem 15.7`) has maximum eigenvalue modulus $\rho(\widehat{𝑭}) \approx 0.9654 \lt 1$, confirming causal stationarity alongside strong persistence driven by the inflation and federal funds equations (own-lag sums ${0.95}$ and ${0.90}$, respectively).

**Note.** Section 15.13 Illustration. Source passage: Ch_15/Ch_15.md, lines 465-467, 497-518; manuscript p. 521-523.

---

### Example (Section 15.21 Illustration)

**Depends on:** Example (Section 15.13 Illustration), Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions), Definition (15.20 orthogonalized impulse response estimator)

**Statement.**
To illustrate we use the three-variable system from Section 15.13. We use the ordering (1) real GDP growth rate, (2) inflation rate, (3) Federal funds interest rate. We discuss the choice later when we discuss identification. We use the estimated VAR(6) and calculate the orthogonalized impulse response functions using the standard VAR estimator.

In Figure 15.1 we display the estimated orthogonalized impulse response of the GDP growth rate in response to a one standard deviation increase in the federal funds rate. Panel (a) shows the impulse response function and panel (b) the cumulative impulse response function. As we discussed earlier the interpretation of the impulse response and the cumulative impulse response depends on whether the variable enters the VAR in differences or in levels. In this case, GDP growth is the first difference of the natural logarithm. Thus panel (a) (the impulse response function) shows the effect of interest rates on the growth rate of GDP. Panel (b) (the cumulative impulse response) shows the effect on the log-level of GDP. The IRF shows that the GDP growth rate is negatively affected in the second quarter after an interest rate increase (a drop of about $0.2 {\char"25}$, non-annualized), and the negative effects continue for several quarters following. The CIRF shows the effect on the level of GDP measured as percentage changes. It shows that an interest rate increase causes GDP to fall for about 8 quarters, reducing GDP by about $0.6 {\char"25}$.

*[Figure 15.1: image not reproduced; see manuscript p. 530.]*
Figure 15.1: Response of GDP Growth to Orthogonalized Fed Funds Shock

**Note (addendum).** Mathematical completion: Because variable ${1}$ enters the VAR as $Y _ {1t} = 100\Delta\log(\mathit{GDP} _ t) = 100(\log\mathit{GDP} _ t - \log\mathit{GDP} _ {t-1})$, telescoping from $t - 1$ to $t + h$ gives $100\log\mathit{GDP} _ {t+h} = 100\log\mathit{GDP} _ {t-1} + \sum _ {\ell=0}^h Y _ {1,t+\ell}$, so the exact response of $100\log\mathit{GDP} _ {t+h}$ to a unit structural shock $\varepsilon _ {jt}$ at time $t$ is $\sum _ {\ell=0}^h \mathop{\mathrm{OIRF}}\nolimits _ {1j}(\ell)$ starting at $\ell = 0$ (`Definition (15.5 cumulative and long-run impulse response)` printed-slip note). Notice why the $\ell = 1$ formula in `Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions)` nevertheless produces the exact log-level response in Figure 15.1(b): here the federal funds rate is ordered third ($j = 3$) and GDP growth first ($i = 1$), so the lower-triangular Cholesky factor $\widehat{𝑩}$ has contemporaneous entry $\widehat{\mathop{\mathrm{OIRF}}\nolimits} _ {13}(0) = [𝑰 _ 3 \widehat{𝑩}] _ {13} = \widehat{b} _ {13} = 0$, making $\sum _ {\ell=0}^h \widehat{\mathop{\mathrm{OIRF}}\nolimits} _ {13}(\ell) = \sum _ {\ell=1}^h \widehat{\mathop{\mathrm{OIRF}}\nolimits} _ {13}(\ell)$ identically (whereas for a shock to GDP itself, $j = 1$, $\widehat{b} _ {11} \gt 0$ must be included at $\ell = 0$).

**Note.** Section 15.21 Illustration. Source passage: Ch_15/Ch_15.md, lines 735-737, 743-744; manuscript p. 529-530.

---

### Example (15.23 monetary policy and aggregate supply shock identification)

**Depends on:** Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Example (Section 15.21 Illustration), Definition (15.22 forecast error decomposition)

**Statement.**
Returning to the empirical illustration it is fairly conventional to order the fed funds rate last. This allows the fed funds rate to respond to contemporeneous information about output and price growth and identifies the fed funds **policy shock** by the assumption that it does not have a contemporenous impact on the other variables. It is not clear, however, how to order the other two variables. For simplicity consider a traditional aggregate supply/aggregate demand model of the determination of output and the price level. If the aggregate supply curve is perfectly inelastic in the short run (one quarter) then output is effectively fixed (sticky) so changes in aggregate demand affect prices but not output. Changes in aggregate supply affect both output and prices. Thus we would want to order GDP first and inflation second. This choice would identify the GDP error as the **aggregate supply shock**. This is the ordering used in our example.

In contrast, suppose that the aggregate supply curve is perfectly elastic in the short run. Then prices are fixed and output is flexible. Changes in aggregate supply affect both price and output but changes in aggregate demand only affect output. In this case we would want to order inflation first and GDP second. This choice identifies the inflation error as the aggregate supply shock, the opposite case from the previous assumption!

If the choice between perfectly elastic and perfectly inelastic aggregate supply is not credible then the supply and demand shocks cannot be separately identified based on ordering alone. In this case the full set of impulse responses and error decompositions are not identified. However, a subset may be identified. In general, if the shocks can be ordered in groups then we can identify any shock for which a group has a single variable. In our example, consider the ordering (1) GDP and inflation; (2) federal funds rate. This means that the model assumes that GDP and inflation do not contemporeneously respond to interest rate movements but no other restrictions are imposed. In this case the fed funds policy shock is identified. This means that impulse responses of all three variables with respect to the policy shock are identified and similarly the forecast error composition of the effect of the fed funds shock on each variable is identified. These can be estimated by a VAR using the ordering (GDP, inflation, federal funds rate) as done in our example or using the ordering (inflation, GDP, federal funds rate). Both choices will lead to the same estimated impulse responses as described. The remaining impulse responses (responses to GDP and inflation shocks), however, will differ across these two orderings.

**Note (addendum).** Mathematical completion: The invariance of the policy-shock impulse responses and forecast error variance shares to reordering $(\mathit{GDP}, \mathit{INF})$ before $F F$ is an instance of a general block-Cholesky theorem (Christiano, Eichenbaum, and Evans (1999, Proposition 4.1)). Partition $Y _ t = (Y _ {1t}^{\prime}, Y _ {2t})^{\prime}$ where $Y _ {1t} \in ℝ^{m-1}$ ($m - 1 = 2$) and $Y _ {2t} \in ℝ$ is ordered last, and let ${\Sigma \gt 0}$ have blocks $\Sigma _ {11}, \sigma _ {12}, \sigma _ {22}$ and lower-triangular Cholesky factor $𝑩$ with blocks $𝑩 _ {11}$, $𝟎$, $b _ {21}^{\prime}$, and $b _ {22} \gt 0$. Expanding $𝑩𝑩^{\prime} = \Sigma$ gives $𝑩 _ {11}𝑩 _ {11}^{\prime} = \Sigma _ {11}$, $b _ {21} = 𝑩 _ {11}^{-1}\sigma _ {12}$, and $b _ {22} = (\sigma _ {22} - \sigma _ {12}^{\prime}\Sigma _ {11}^{-1}\sigma _ {12})^{1/2} \gt 0$ (since $b _ {21}^{\prime}b _ {21} = \sigma _ {12}^{\prime}𝑩 _ {11}^{-1\prime}𝑩 _ {11}^{-1}\sigma _ {12} = \sigma _ {12}^{\prime}\Sigma _ {11}^{-1}\sigma _ {12}$). Now transform $Y _ t$ to $\widetilde{Y} _ t = 𝑷Y _ t$ via $𝑷 = \mathop{\mathrm{diag}}\nolimits(𝑸 _ 1, 1)$ for *any* orthogonal matrix $𝑸 _ 1 \in O(m - 1)$ (in particular the ${2 \times 2}$ swap matrix permuting $\mathit{GDP}$ and $\mathit{INF}$). By equivariance of OLS and Wold projections, $\widetilde{\Theta} _ h = 𝑷\Theta _ h𝑷^{\prime}$ and $\widetilde{\Sigma} = 𝑷\Sigma 𝑷^{\prime}$, whose $(m, m)$ Schur complement is $\sigma _ {22} - (𝑸 _ 1\sigma _ {12})^{\prime}(𝑸 _ 1\Sigma _ {11}𝑸 _ 1^{\prime})^{-1}(𝑸 _ 1\sigma _ {12}) = \sigma _ {22} - \sigma _ {12}^{\prime}\Sigma _ {11}^{-1}\sigma _ {12} = b _ {22}^2$; hence the $m$-th column of $\widetilde{𝑩} = \mathop{\mathrm{chol}}\nolimits(\widetilde{\Sigma})$ is identically $\widetilde{b} _ m = (0, \dots, 0, b _ {22})^{\prime} = 𝑷b _ m$. Mapping the $m$-th structural response back to the original variable ordering yields $𝑷^{\prime}\widetilde{\Theta} _ h\widetilde{b} _ m = 𝑷^{\prime}(𝑷\Theta _ h𝑷^{\prime})(𝑷b _ m) = \Theta _ h b _ m = b _ {22}\Theta _ h 𝒆 _ m$ (and similarly $\varepsilon _ {mt} = b _ {22}^{-1}(e _ {mt} - \sigma _ {12}^{\prime}\Sigma _ {11}^{-1}e _ {1t})$ and $\mathrm{FE} _ {im}(h){}$), which are algebraically identical in population and in every finite OLS sample across all permutations or rotations of $Y _ {1t}$.

**Note.** Preceding this passage in Section 15.23, the text motivates recursive Cholesky orderings as contemporaneous exclusion restrictions ordering variables from most predetermined ('sticky', such as output) to fastest-responding (such as financial variables and policy rates). Section 15.23 Identification of Recursive VARs. Source passage: Ch_15/Ch_15.md, lines 812-816; manuscript p. 532.

**Note (references).** (1) Christiano, Lawrence J., Martin Eichenbaum, and Charles L. Evans (1999): “Monetary policy shocks: What have we learned and to what end?” in John B. Taylor and Michael Woodford (editors) *Handbook of Macroeconomics*, Volume 1A, 65-148, North Holland. · [DOI 10.1016/s1574-0048(99)01005-8](https://doi.org/10.1016/s1574-0048%2899%2901005-8)

---

### Example (Section 15.24 Oil Price Shocks)

**Depends on:** Definition (15.12 Akaike information criterion for VAR lag selection), Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions), Definition (15.20 orthogonalized impulse response estimator)

**Statement.**
To further illustrate the identification of impulse response functions by recursive structural assumptions we repeat here some of the analysis from Kilian (2009). His paper concerns the identification of the factors affecting crude oil prices, in particular separating supply and demand shocks. The goal is to determine how oil prices respond to economic shocks and how the responses differ by the type of shock.

To answer this question Kilian uses a three-variable VAR with monthly measures of global oil production, global economic activity, and the global price of crude oil for 1973m2-2007m12. He uses global variables since the price of crude oil is globally determined. One innovation in the paper is that Kilian develops a new index of global economic activity based on ocean freight rates. His motivation is that shipping rates are directly related to the global demand for industrial commodities. This data set is posted on the textbook webpage as `Kilian2009`.

Kilian argues that these three variables are determined by three economic shocks: oil supply, aggregate demand, and oil demand. He suggests that oil supply shocks should be thought of as disruptions in production, processing, or shipping. Aggregate demand is global economic activity. Kilian also argues that oil demand shocks are primarily due to the precautionary demand for oil driven by uncertainty about future oil supply shortfalls.

To identify the shocks Kilian makes the following exclusion restrictions. First, he assumes that the short-run (one month) supply of crude oil is inelastic with respect to price. Equivalently, oil production takes at least one month to respond to price changes. This restriction is believed to be plausible because of technological factors in crude oil production. It is costly to open new oil fields; and it is nearly impossible to cap an oil well once tapped. Second, Kilian assumes that in the short-run (one month) global real economic activity does not respond to changes in oil prices (due to shocks specific to the oil market), while economic activity is allowed to respond to oil production shocks. This assumption is viewed by Kilian as plausible due to the sluggishness in the response of economic activity to price changes. Crude oil prices, however, are allowed to respond simultaneously to all three shocks.

Kilian's identification strategy is similar to that described in the previous section for the simple aggregate demand/aggregate supply model. The separation of supply and demand shocks is achieved by exclusion restrictions which imply short-run inelasticities. The plausibility of these assumptions rests in part on the monthly frequency of the data. While it is plausible that oil production and economic activity may not respond within one month to price shocks, it is much less plausible that there is no response for a full quarter. Kilian's least convincing identifying assumption (in my opinion) is the assumption that economic activity does not respond simultaneously to oil price changes. While much economic activity is pre-planned and hence sluggish to respond, some economic activity (recreational driving, for example) may immediately respond to price changes.

Kilian estimates the three-variable VAR using 24 lags and calculates the orthogonalized impulse response functions using the ordering implied by these assumptions. He does not discuss the choice of 24 lags but presumably this is intended to allow for flexible dynamic responses. If the AIC is used for model selection, three lags would be selected. For the analysis reported here I used 4 lags. The results are qualitatively similar to those obtained using 24 lags. For ease of interpretation oil supply is entered negatively (multiplied by -1) so that all three shocks are scaled to increase oil prices. Two impulse response functions for the price of crude oil are displayed in Figure 15.2 for 1-24 months. Panel (a) displays the response of crude oil prices due to an oil supply shock; panel (b) displays the response due to an aggregate demand shock. Notice that both figures have been displayed using the same y-axis scalings so that the figures are comparable.

What is noticeable about the figures is how differently crude oil prices respond to the two shocks. Panel (a) shows that oil prices are only minimally affected by oil production shocks. There is an estimated small short term increase in oil prices, but it is not statistically significant and it reverses within one year. In contrast, panel (b) shows that oil prices are significantly affected by aggregate demand shocks and the effect cumulatively increases over two years. Presumaby, this is because economic activity relies on crude oil and output growth is positively serially correlated.

The Kilian (2009) paper is an excellent example of how recursive orderings can be used to identify an orthogonalized VAR through a careful discussion of the causal system and the use of monthly observations.

*[Figure 15.2: image not reproduced; see manuscript p. 534.]*
Figure 15.2: Response of Oil Prices to Orthogonalized Shocks

**Note (addendum).** Mathematical completion: Over the monthly sample `1973m2-2007m12` (${419}$ monthly observations), Kilian's $m = 3$, $p = 24$ specification estimates $K(24) = 3(3 \times 24 + 1) = 219$ slope/intercept parameters on $n = 419 - 24 = 395$ effective observations (${73}$ regressors per equation), compared with $K(4) = 39$ parameters for $p = 4$. Entering global oil production negatively replaces $Y _ t$ by $\widetilde{Y} _ t = 𝑺Y _ t$ with $𝑺 = \mathop{\mathrm{diag}}\nolimits(-1, 1, 1)$ ($𝑺^2 = 𝑰 _ 3$): then $\widetilde{e} _ t = 𝑺e _ t$, $\widetilde{\Theta} _ h = 𝑺\Theta _ h𝑺$, and $\widetilde{\Sigma} = 𝑺\Sigma 𝑺$. Notice that $𝑺\mathop{\mathrm{chol}}\nolimits(\Sigma)$ would have negative $(1, 1)$ entry $-b _ {11} \lt 0$, violating `Definition (A.16 Cholesky decomposition)`; instead, post-multiplying by $𝑺$ gives $\mathop{\mathrm{chol}}\nolimits(\widetilde{\Sigma}) = 𝑺\mathop{\mathrm{chol}}\nolimits(\Sigma)𝑺$ (lower triangular with positive diagonal $(b _ {11}, b _ {22}, b _ {33}){}$), so $\widetilde{\varepsilon} _ t = 𝑺\varepsilon _ t = (-\varepsilon _ {1t}, \varepsilon _ {2t}, \varepsilon _ {3t})^{\prime}$ and $\widetilde{\mathop{\mathrm{OIRF}}\nolimits}(h) = \widetilde{\Theta} _ h \mathop{\mathrm{chol}}\nolimits(\widetilde{\Sigma}) = 𝑺\Theta _ h\mathop{\mathrm{chol}}\nolimits(\Sigma)𝑺$, which flips the sign of column ${1}$ for variables ${2}$ and ${3}$ (redefining a positive unit shock $\widetilde{\varepsilon} _ {1t} = +1$ as a supply *disruption* $\varepsilon _ {1t} = -1$) while leaving columns ${2}$ and ${3}$ of rows ${2}$ and ${3}$ unchanged.

**Note.** Section 15.24 Oil Price Shocks. Source passage: Ch_15/Ch_15.md, lines 820-834, 840-841; manuscript p. 532-534.

**Note (references).** (1) Kilian, Lutz (2009): “Not all oil price shocks are alike: Disentangling demand and supply shocks in the crude oil market,” *American Economic Review*, 99, 1053-1069. · [DOI 10.1257/aer.99.3.1053](https://doi.org/10.1257/aer.99.3.1053)

---

### Example (15.25 Blanchard and Perotti 2002 fiscal SVAR)

**Depends on:** Definition (15.12 Akaike information criterion for VAR lag selection), Definition (15.25 structural VAR with short-run restrictions and structural IRF)

**Statement.**
We will illustrate by using a simplified version of the model employed by Blanchard and Perotti (2002) who were interested in decomposing the effects of government spending and taxes on GDP. They proposed a three-variable system consisting of real government spending (net of transfers), real tax revenues (including transfer payments as negative taxes), and real GDP. All variables are measured in logs. They start with the restrictions $a _ {21}=a _ {12}=b _ {31}=b _ {32}=b _ {13}=b _ {23}=0$, or

$$
    𝑨=\left[\begin{array}{ccc}
    1 & 0 & a _ {13} \cr
    0 & 1 & a _ {23} \cr
    a _ {31} & a _ {32} & 1
    \end{array}\right], \quad 𝑩=\left[\begin{array}{ccc}
    b _ {11} & b _ {12} & 0 \cr
    b _ {21} & b _ {22} & 0 \cr
    0 & 0 & b _ {33}
    \end{array}\right] .
$$

This is done so that that the relationship between the shocks $\varepsilon _ {1 t}$ and $\varepsilon _ {2 t}$ is treated as reduced-form but the coefficients in the $𝑨$ matrix can be interpreted as contemporeneous elasticities between the variables. For example, $a _ {23}$ is the within-quarter elasticity of tax revenue with respect to GDP, $a _ {31}$ is the within-quarter elasticity of GDP with respect to government spending, etc.

We just described six restrictions while nine are required for identification. Blanchard and Perotti (2002) made a strong case for two additional restrictions. First, the within-quarter elasticity of government spending with respect to GDP is zero, $a _ {13}=0$. This is because government fiscal policy does not (and cannot) respond to news about GDP within the same quarter. Since the authors defined government spending as net of transfer payments there is no "automatic stabilizer" component of spending. Second, the within-quarter elasticity of tax revenue with respect to GDP can be estimated from existing microeconometric studies. The authors survey the available literature and set $a _ {23}=-2.08$. To fully identify the model we need one final restriction. The authors argue that there is no clear case for any specific restriction, and so impose a recursive $𝑩$ matrix (setting $b _ {12}=0$ ) and experiment with the alternative $b _ {21}=0$, finding that the two specifications are near-equivalent since the two shocks are nearly uncorrelated. In summary the estimated model takes the form

$$
    𝑨=\left[\begin{array}{ccc}
    1 & 0 & 0 \cr
    0 & 1 & -2.08 \cr
    a _ {31} & a _ {32} & 1
    \end{array}\right], \quad 𝑩=\left[\begin{array}{ccc}
    b _ {11} & 0 & 0 \cr
    b _ {21} & b _ {22} & 0 \cr
    0 & 0 & b _ {33}
    \end{array}\right] .
$$

Blanchard and Perotti (2002) make use of both matrices $𝑨$ and $𝑩$. Other authors use either the simpler structure $𝑨 e _ {t}=\varepsilon _ {t}$ or $e _ {t}=𝑩 \varepsilon _ {t}$. In general, either of the two simpler structures are simpler to compute and interpret.

We replicate a simplified version of Blanchard-Perotti (2002). We use ${ }^{2}$ quarterly variables from FRED-QD for 1959-2017: real GDP (*gdpc1*), real tax revenue (*fgrecptx*), and real government spending (*gcec1*), all in natural logarithms. Using the AIC for lag length selection we estimate VARs from one to eight lags and select a VAR(5). The model also includes a linear and quadratic function of time ${ }^{3}$. In Figure 15.3 we display the estimated structural impulse responses of GDP with respect to government spending (panel (a)) and tax shocks (panel (b)). The estimated impulse responses are similar to those reported by Blanchard-Perotti.

*[Figure 15.3: image not reproduced; see manuscript p. 536.]*
Figure 15.3: Response of GDP to Government Spending and Tax Shocks

In panel (a) we see that the effect of a 1\% government spending shock on GDP is positive, small (around 0.2\%), but persistent, remaining stable at 0.2\% for four years. In panel (b) we see that the effect of a 1\% tax revenue shock is quite different. The effect on GDP is negative and persistent, and more substantial than the effect of a spending shock, reaching about -0.5\% at six quarters. Together, the impulse response estimates show that changes in government spending and tax revenue have meaningful economic impacts. Increased spending has a positive effect on GDP while increased taxes has a negative effect.

The Blanchard-Perotti (2002) paper is an excellent example of how credible exclusion restrictions can be used to identify a non-recursive structural system to help answer an important economic question. The within-quarter exogeneity of government spending is compelling and the use of external information to fix the elasticity of tax revenue with respect to GDP is clever.

**Referenced equations:**

$$
    𝑨 e _ {t}=𝑩 \varepsilon _ {t} \qquad (15.21)
$$

$$
    𝑨=\left[\begin{array}{ccc}
    1 & a _ {12} & a _ {13} \cr
    a _ {21} & 1 & a _ {23} \cr
    a _ {31} & a _ {32} & 1
    \end{array}\right], \quad 𝑩=\left[\begin{array}{lll}
    b _ {11} & b _ {12} & b _ {13} \cr
    b _ {21} & b _ {22} & b _ {23} \cr
    b _ {31} & b _ {32} & b _ {33}
    \end{array}\right] . \qquad (15.22)
$$

$$
    𝑨 \Sigma 𝑨^{\prime}=𝑩 𝑩^{\prime} . \qquad (15.23)
$$

**Note (addendum).** Mathematical completion: Under $\Sigma = (\sigma _ {ij}) _ {1 \le i,j \le 3} \gt 0$, $\det 𝑨 = 1 + 2.08 a _ {32} \ne 0$, and sign normalizations $b _ {11}, b _ {22}, b _ {33} \gt 0$, the six free parameters $(b _ {11}, b _ {21}, b _ {22}, a _ {31}, a _ {32}, b _ {33})$ in the estimated Blanchard-Perotti matrices $𝑨$ and $𝑩$ are **globally uniquely identified** in closed form from $𝑨\Sigma 𝑨^{\prime} = 𝑩𝑩^{\prime}$ (15.23) (`Procedure (15.26 sequential IV check for SVAR identification)`): row 1 gives $e _ {1t} = b _ {11}\varepsilon _ {1t}$ so $b _ {11} = \sqrt{\sigma _ {11}} \gt 0$ and $\varepsilon _ {1t} = e _ {1t}/b _ {11}$; row 2 sets $w _ {2t} := e _ {2t} - 2.08 e _ {3t} = b _ {21}\varepsilon _ {1t} + b _ {22}\varepsilon _ {2t}$, giving $b _ {21} = 𝔼[w _ {2t}\varepsilon _ {1t}] = (\sigma _ {21} - 2.08\sigma _ {31})/\sqrt{\sigma _ {11}}$ and $b _ {22} = (\mathop{\mathrm{var}}\nolimits[w _ {2t}] - b _ {21}^2)^{1/2} \gt 0$ (strictly positive since $(e _ {1t}, w _ {2t})$ are linearly independent under ${\Sigma \gt 0}$); and row 3 ($e _ {3t} = -a _ {31}e _ {1t} - a _ {32}e _ {2t} + b _ {33}\varepsilon _ {3t}$) is identified by IV of $e _ {3t}$ on $(e _ {1t}, e _ {2t})$ using $(e _ {1t}, w _ {2t})$, whose ${2 \times 2}$ relevance determinant equals $\det 𝔼[(e _ {1t}, w _ {2t})^{\prime}(e _ {1t}, e _ {2t})] = b _ {11}^2 b _ {22}^2 / (1 + 2.08 a _ {32}) \ne 0$, yielding unique $(a _ {31}, a _ {32})$ and $b _ {33} = (\mathop{\mathrm{var}}\nolimits[e _ {3t} + a _ {31}e _ {1t} + a _ {32}e _ {2t}])^{1/2} \gt 0$. Regarding Footnote 3, by `Theorem 3.2` (FWL), including $(1, t, t^2)$ directly in the $\mathop{\mathrm{VAR}}\nolimits(5)$ is algebraically identical in finite samples to first regressing $Y _ t$ *and each lag vector* $Y _ {t-\ell}$ ($\ell = 1, \dots, 5$*) separately* on $(1, t, t^2)$ over the estimation window $t = 1, \dots, n$, whereas detrending the single raw series once over $t = -4, \dots, n$ prior to forming lags differs by $O _ p(n^{-1})$ endpoint terms and is asymptotically equivalent.

**Note.** Footnotes 2 and 3 note that the FRED-QD series (*gdpc1*, *fgrecptx*, *gcec1*) are similar to but not identical to those used by Blanchard and Perotti (2002), and that including a linear and quadratic time trend in the VAR is equivalent by the Frisch-Waugh-Lovell theorem to the authors' quadratic detrending. Section 15.25 Structural VARs. Source passage: Ch_15/Ch_15.md, lines 881-911, 935-942; manuscript p. 535-537.

**Note (references).** (1) Blanchard, Olivier and Roberto Perotti (2002): “An empirical characterization of the dynamic effects of changes in government spending and taxes on output,” *Quarterly Journal of Economics*, 117, 1329-1368. · [DOI 10.1162/003355302320935043](https://doi.org/10.1162/003355302320935043) (2) Blanchard, Olivier Jean and Roberto Perotti (2002): “An empirical characterization of the dynamic effects of changes in government spending and taxes on output,” *Quarterly Journal of Economics*, 117, 1329-1368. · [DOI 10.1162/003355302320935043](https://doi.org/10.1162/003355302320935043)

---

### Example (15.26 Keating 1992 four-variable SVAR identification)

**Depends on:** Definition (15.25 structural VAR with short-run restrictions and structural IRF), Procedure (15.26 sequential IV check for SVAR identification)

**Statement.**
Consider another example based on Keating (1992). He estimated a four-variable system with prices, the fed funds rate, M2, and GDP. His model for the errors takes the form $𝑨 e _ {t}=\varepsilon _ {t}$. Written out explicitly:

$$
    \begin{aligned}
    e _ {P} & =\varepsilon _ {A S} \cr
    e _ {F F} & =a _ {23} e _ {M}+\varepsilon _ {M S} \cr
    e _ {M} & =a _ {31}\left(e _ {P}+e _ {G D P}\right)+a _ {32} e _ {F F}+\varepsilon _ {M D} \cr
    e _ {G D P} & =a _ {41} e _ {P}+a _ {42} e _ {F F}+a _ {43} e _ {M}+\varepsilon _ {I S}
    \end{aligned}
$$

where the four shocks are "aggregate supply", "money supply", "money demand", and "I-S". This structure can be based on the following assumptions: An elastic short-run aggregate supply curve (prices do not respond within a quarter); a simple monetary supply policy (the fed funds rate only responds within quarter to the money supply); money demand only responds to nominal output (log price plus log real output) and fed funds rate within a quarter; and unrestricted I-S curve.

To analyze conditions for identification we start by checking the order condition. There are 10 coefficients in the system (including the four variances), which equals $m(m+1) / 2$ because $m=4$. Thus the order condition is exactly satisfied.

We check the equations for identification. We start with the first equation. It has no coefficients so is identified and thus so is $\varepsilon _ {A S}$. The second equation has one coefficient. We can use $\varepsilon _ {A S}$ as an instrument because it is uncorrelated with $\varepsilon _ {M S}$. The relevance condition will hold if $\varepsilon _ {A S}$ is correlated with $e _ {M}$. From the third equation we see that this will hold if $a _ {31} \neq 0$. Given this assumption $a _ {23}$ and $\varepsilon _ {M S}$ are identified. The third equation has two coefficients so we can use $\left(\varepsilon _ {A S}, \varepsilon _ {M S}\right)$ as instruments because they are uncorrelated with $\varepsilon _ {M D} . \varepsilon _ {M S}$ is correlated with $e _ {F F}$ and $\varepsilon _ {A S}$ is correlated with $e _ {P}$. Thus the relevance condition is satisfied. The final equation has three coefficients so we use ( $\varepsilon _ {A S}, \varepsilon _ {M S}, \varepsilon _ {M D}$ ) as instruments. They are uncorrelated with $\varepsilon _ {I S}$ and correlated with the variables ( $e _ {P}, e _ {F F}, e _ {M}$ ) so this equation is identified.

We find that the system is identified if $a _ {31} \neq 0$. This requires that money demand responds to nominal GDP which is a prediction from standard monetary economics. This condition seems reasonable. Regardless, the point of this exercise is to determine specific conditions for identification and articulate them in your analysis.

**Referenced equations:**

$$
    𝑨 e _ {t}=𝑩 \varepsilon _ {t} \qquad (15.21)
$$

**Note (addendum).** Mathematical completion: Solving the simultaneous ${4 \times 4}$ system $𝑨e _ t = \varepsilon _ t$ explicitly reveals two additional identification conditions omitted in the text's informal inspection. Ordering $e _ t = (e _ P, e _ {FF}, e _ M, e _ {GDP})^{\prime}$ and $\varepsilon _ t = (\varepsilon _ {AS}, \varepsilon _ {MS}, \varepsilon _ {MD}, \varepsilon _ {IS})^{\prime}$ with $\Sigma _ {\varepsilon} = \mathop{\mathrm{diag}}\nolimits(\sigma _ {AS}^2, \sigma _ {MS}^2, \sigma _ {MD}^2, \sigma _ {IS}^2) \gt 0$ ($\Sigma = 𝑨^{-1}\Sigma _ {\varepsilon}𝑨^{-1\prime} \gt 0$), cofactor expansion gives $\det 𝑨 = 1 - a _ {32}a _ {23} - a _ {31}(a _ {42}a _ {23} + a _ {43})$, so **invertibility of $𝑨$ first requires $\det 𝑨 \ne 0$**. Next, check the sequential IV rank conditions (`Procedure (15.26 sequential IV check for SVAR identification)`): (1) Equation 1 identifies $\varepsilon _ {AS} = e _ P$ directly. (2) In Equation 2 ($e _ {FF} = a _ {23}e _ M + \varepsilon _ {MS}$), substituting $e _ P = \varepsilon _ {AS}$, $e _ {FF} = a _ {23}e _ M + \varepsilon _ {MS}$, and $e _ {GDP} = a _ {41}\varepsilon _ {AS} + (a _ {42}a _ {23} + a _ {43})e _ M + a _ {42}\varepsilon _ {MS} + \varepsilon _ {IS}$ into Equation 3 gives $(\det 𝑨)e _ M = a _ {31}(1 + a _ {41})\varepsilon _ {AS} + (a _ {32} + a _ {31}a _ {42})\varepsilon _ {MS} + \varepsilon _ {MD} + a _ {31}\varepsilon _ {IS}$; thus $\mathop{\mathrm{cov}}\nolimits(\varepsilon _ {AS}, e _ M) = (\det 𝑨)^{-1}a _ {31}(1 + a _ {41})\sigma _ {AS}^2$, so instrument relevance for $a _ {23}$ requires **both $a _ {31} \ne 0$ and $1 + a _ {41} \ne 0$** (if $a _ {41} = -1$, an aggregate supply shock raises $e _ P$ by ${1}$ and lowers $e _ {G D P}$ by ${1}$, leaving nominal output $e _ P + e _ {G D P}$ unchanged and rendering $\varepsilon _ {AS}$ uncorrelated with $e _ M$). (3) In Equation 3 ($e _ M = a _ {31}(e _ P + e _ {GDP}) + a _ {32}e _ {FF} + \varepsilon _ {MD}$), the ${2 \times 2}$ instrument-regressor covariance matrix $𝔼[(e _ P + e _ {GDP}, e _ {FF})^{\prime}(\varepsilon _ {AS}, \varepsilon _ {MS})]$ equals $𝑴 _ 3 \mathop{\mathrm{diag}}\nolimits(\sigma _ {AS}^2, \sigma _ {MS}^2)$ where direct calculation gives $\det 𝑴 _ 3 = (1 + a _ {41})/\det 𝑨$, so Equation 3 is identified if and only if **$1 + a _ {41} \ne 0$** (and $\det 𝑨 \ne 0$). (4) In Equation 4, $𝔼[(e _ P, e _ {FF}, e _ M)^{\prime}(\varepsilon _ {AS}, \varepsilon _ {MS}, \varepsilon _ {MD})] = [𝑨^{-1}] _ {1:3,1:3}\mathop{\mathrm{diag}}\nolimits(\sigma _ {AS}^2, \sigma _ {MS}^2, \sigma _ {MD}^2)$, whose leading ${3 \times 3}$ inverse minor by Jacobi's complementary minor identity (Horn and Johnson (2012, Section 0.8.4)) has determinant $A _ {44}/\det 𝑨 = 1/\det 𝑨 \ne 0$. Hence under $\Sigma _ {\varepsilon} \gt 0$, Keating's SVAR is globally identified if and only if $\det 𝑨 = 1 - a _ {32}a _ {23} - a _ {31}(a _ {42}a _ {23} + a _ {43}) \ne 0$, $a _ {31} \ne 0$, and $a _ {41} \ne -1$.

**Note.** Section 15.26 Identification of Structural VARs. Source passage: Ch_15/Ch_15.md, lines 966-983; manuscript p. 537-538.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Keating, John W. (1992): “Structural approaches to vector autoregressions,” *Federal Reserve Bank of St. Louis Review*, 74, 37-57. · [DOI 10.20955/r.74.37-57](https://doi.org/10.20955/r.74.37-57)

---

### Example (Section 15.28 Blanchard and Quah 1989 Illustration)

**Depends on:** Definition (15.12 Akaike information criterion for VAR lag selection), Definition (15.22 forecast error decomposition), Definition (15.27 structural VAR with long-run restrictions)

**Statement.**
As we described in the previous section, Blanchard and Quah (1989) estimated a bivariate VAR in GDP growth and the unemployment rate assuming that the the structural shocks are aggregate supply and aggregate demand imposing that that the long-run response of GDP with respect to aggregate demand is zero. Their original application used U.S. data for 1950-1987. We revisit using FRED-QD (1959-2017). While Blanchard and Quah used a VAR(8) model the AIC selects a VAR(3). We use a VAR(4). To ease the interpretation of the impulse responses the unemployment rate is entered negatively (multiplied by -1) so that both series are pro-cyclical and positive shocks increase output. Blanchard and Quah used a careful detrending method; instead we including a linear time trend in the estimated VAR.

The fitted reduced form model coefficients satisfy

$$
    \widehat{𝑨}(1)=𝑰 _ {m}-\sum _ {j=1}^{4} \widehat{𝑨} _ {j}=\left(\begin{array}{cc}
    0.42 & 0.05 \cr
    -0.15 & 0.04
    \end{array}\right)
$$

and the residual covariance matrix is

$$
    \widehat{\Sigma}=\left(\begin{array}{ll}
    0.531 & 0.095 \cr
    0.095 & 0.053
    \end{array}\right) .
$$

We calculate

$$
    \begin{gathered}
    \widehat{𝑪}=\mathop{\mathrm{chol}}\nolimits\left(\widehat{𝑨}(1)^{-1} \widehat{\Sigma} \widehat{𝑨}(1)^{-1 \prime}\right)=\left(\begin{array}{cc}
    1.00 & 0 \cr
    4.75 & 5.42
    \end{array}\right) \cr
    \widehat{𝑩}=\widehat{𝑨}(1) \widehat{𝑪}=\left(\begin{array}{ll}
    0.67 & 0.28 \cr
    0.05 & 0.23
    \end{array}\right) .
    \end{gathered}
$$

Examining $\widehat{𝑩}$, the unemployment rate is contemporeneously mostly affected by the aggregate demand shock, while GDP growth is affected by both shocks.

Using this square root of $\widehat{\Sigma}$ we construct the structural impulse response functions as a function of the two shocks (aggregate supply and aggregate demand). In Figure 15.4 we display the estimated structural impulse responses of the (negative) unemployment rate. Panel (a) displays the impulse response of the unemployment rate with respect to the aggregate supply shock. whiled panel (b) displays the impulse response of the unemployment rate with respect to the aggregate demand shock. Displayed are 95\% normal approximation bootstrap intervals, calculated from 10,000 bootstrap replications. The estimated impulse responses have similar hump shapes with a peak around four quarters, and are similar to those found by Blanchard and Quah (1989).

Let's examine and contrast panels (a) and (b) of Figure 15.4. The response to a supply shock (panel (a)) takes several quarters to take effect, peaks around 5 quarters, and then decays. The response to a demand shock (panel (b)) is more immediate, peaks around 4 quarters, and then decays. Both are near zero by 6 years. The confidence intervals for the supply shock impulse responses are wider than those for the demand shocks indicating that the estimates of the impulse responses due to supply shocks are not precisely estimated.

Figure 15.5 displays the estimated structural forecast error decompositions. Since there are only two errors we only display the percentage squared error due to the supply shock. In panel (a) we display the forecast error decomposition for GDP and in panel (b) the forecast error decomposition for the unemployment rate. We can see that about 80\% of the fluctuations in GDP are attributed to the supply shock. For the unemployment rate the short-term fluctuations are mostly attributed to the demand shock but the long-run impact is about 40\% due to the supply shock. The confidence intervals are very wide, however, indicating that these estimates are not precise.

*[Figure 15.4: image not reproduced; see manuscript p. 541.]*
Figure 15.4: Response of Unemployment Rate

It is fascinating that the structural impulse response estimates shown here are nearly identical to those found by Blanchard and Quah (1989) despite the fact that we have used a considerably different sample period.

*[Figure 15.5: image not reproduced; see manuscript p. 542.]*
Figure 15.5: Forecast Error Decomposition, Percent due to Supply Shock

**Referenced equations:**

$$
    𝑪=\left[\begin{array}{cc}
    c _ {11} & 0 \cr
    c _ {21} & c _ {22}
    \end{array}\right] . \qquad (15.24)
$$

$$
    𝑪 𝑪^{\prime}=𝑨(1)^{-1} 𝑩 𝑩^{\prime} 𝑨(1)^{-1 \prime}=𝑨(1)^{-1} \Sigma 𝑨(1)^{-1 \prime} . \qquad (15.25)
$$

**Note (addendum).** Mathematical completion: From the displayed rounded matrices $\widehat{𝑨}(1)$ and $\widehat{\Sigma}$, $\det\widehat{𝑨}(1) = (0.42)(0.04) - (0.05)(-0.15) = 0.0243 \gt 0$, confirming invertibility of $\widehat{𝑨}(1)$ while highlighting how close $\widehat{𝑨}(1)$ is to singularity due to high persistence of the (negated) unemployment rate ($\widehat{A} _ {22}(1) = 0.04$): evaluating $\mathop{\mathrm{chol}}\nolimits(\widehat{𝑨}(1)^{-1}\widehat{\Sigma}\widehat{𝑨}(1)^{-1\prime})$ at the two-decimal rounded inputs gives $\widehat{c} _ {11} = 1.01, \widehat{c} _ {21} = 4.96, \widehat{c} _ {22} = 5.63$ (and $\widehat{𝑩}$ with rows $(0.67, 0.28)$ and $(0.05, 0.23){}$), matching the printed $\widehat{c} _ {11} = 1.00, \widehat{c} _ {21} = 4.75, \widehat{c} _ {22} = 5.42$ up to two-digit pre-inversion rounding of $\widehat{𝑨}(1)$ because $\Vert\widehat{𝑨}(1)^{-1}\Vert _ 2 \approx 20.1$ magnifies ${0.005}$ rounding perturbations by an order of magnitude—the exact ill-conditioning mechanism responsible for the wide bootstrap confidence bands in Figures 15.4 and 15.5 (Kilian and Lütkepohl (2017, Section 10.1)). Note also that negating unemployment ($\widetilde{Y} _ t = 𝑺Y _ t$, $𝑺 = \mathop{\mathrm{diag}}\nolimits(1, -1){}$) replaces $𝑨(1)^{-1}\Sigma 𝑨(1)^{-1\prime}$ by $𝑺\boldsymbol{\Omega} _ {\mathrm{LR}}𝑺$, whose positive-diagonal Cholesky factor is $𝑺𝑪𝑺$ (preserving $c _ {12} = 0$ and flipping the sign of $c _ {21}$ and of the second shock $\widetilde{\varepsilon} _ {2t} = -\varepsilon _ {2t}$ so positive demand shocks lower unemployment).

**Note.** Section 15.28 Blanchard and Quah (1989) Illustration. Source passage: Ch_15/Ch_15.md, lines 1050-1096, 1134-1135; manuscript p. 540-542.

**Note (references).** (1) Blanchard, Olivier Jean and Danny Quah (1989): “The dynamic effects of aggregate demand and supply disturbances,” *American Economic Review*, 79, 655-673. · [Working-paper DOI 10.3386/w2737](https://doi.org/10.3386/w2737) (2) Kilian, Lutz and Helmut Lütkepohl: (2017): *Structural Vector Autoregressive Analysis*, Cambridge University Press. · [DOI 10.1017/9781108164818](https://doi.org/10.1017/9781108164818)
