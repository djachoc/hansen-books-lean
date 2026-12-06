<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch15.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 7 entries (7 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (Section 15.13 Illustration)

**Depends on:** Definition (15.9 VAR least squares estimator), Definition (15.11 VAR covariance matrix estimators), Definition (15.12 Akaike information criterion for VAR lag selection)

**Statement.**
We estimate a three-variable system which is a simplified version of a model often used to study the impact of monetary policy. The three variables are quarterly from FRED-QD: real GDP growth rate $\left(100 \Delta \log \left(\mathit{GDP}_{t}\right)\right)$, GDP inflation rate $\left(100 \Delta \log \left(P_{t}\right)\right)$, and the Federal funds interest rate. VARs from lags 1 through 8 were estimated by least squares. The model with the smallest AIC is the VAR(6). The coefficient estimates and (homoskedastic) standard errors for the VAR(6) are reported in Table 15.1.

Examining the coefficients in the table we can see that GDP displays a moderate degree of serial correlation and shows a large response to the federal funds rate, especially at lags 2 and 3. Inflation also displays serial correlation, shows minimal response to GDP, and also has meaningful response to the federal funds rate. The federal funds rate has the strongest serial correlation. Overall, it is difficult to read too much meaning into the coefficient estimates due to the complexity of the interactions. Because of this difficulty it is typical to focus on other representations of the coefficient estimates such as impulse responses which we discuss in the upcoming sections.

Table 15.1: Vector Autoregression
| | GDP | INF | FF |
| :--- | :--- | :--- | :--- |
| $\mathit{GDP}_{t-1}$ | 0.25 <br> (0.07) | 0.01 <br> (0.02) | 0.08 <br> (0.02) |
| $\mathit{GDP}_{t-2}$ | 0.23 <br> (0.07) | -0.02 <br> (0.02) | 0.04 <br> (0.02) |
| $\mathit{GDP}_{t-3}$ | 0.00 <br> (0.07) | 0.03 <br> (0.02) | 0.01 <br> (0.02) |
| $\mathit{GDP}_{t-4}$ | 0.14 <br> (0.07) | 0.04 <br> (0.02) | -0.02 <br> (0.02) |
| $\mathit{GDP}_{t-5}$ | -0.02 <br> (0.07) | -0.03 <br> (0.02) | 0.04 <br> (0.02) |
| $\mathit{GDP}_{t-6}$ | 0.05 <br> (0.06) | -0.00 <br> (0.02) | -0.01 <br> (0.02) |
| $\mathit{INF}_{t-1}$ | 0.11 <br> (0.20) | 0.57 <br> (0.07) | 0.01 <br> (0.05) |
| $\mathit{INF}_{t-2}$ | -0.17 <br> (0.23) | 0.10 <br> (0.08) | 0.17 <br> (0.06) |
| $\mathit{INF}_{t-3}$ | 0.01 <br> (0.23) | 0.09 <br> (0.08) | -0.05 <br> (0.06) |
| $\mathit{INF}_{t-4}$ | 0.16 <br> (0.23) | 0.14 <br> (0.08) | -0.05 <br> (0.06) |
| $\mathit{INF}_{t-5}$ | 0.12 <br> (0.24) | -0.05 <br> (0.08) | -0.05 <br> (0.06) |
| $\mathit{INF}_{t-6}$ | -0.14 <br> (0.21) | 0.10 <br> (0.07) | 0.09 <br> (0.05) |
| $F F_{t-1}$ | 0.13 <br> (0.26) | 0.28 <br> (0.08) | 1.14 <br> (0.07) |
| $F F_{t-2}$ | -1.50 <br> (0.38) | -0.27 <br> (0.12) | -0.53 <br> (0.10) |
| $F F_{t-3}$ | 1.40 <br> (0.40) | 0.12 <br> (0.13) | 0.53 <br> (0.10) |
| $F F_{t-4}$ | -0.57 <br> (0.41) | -0.13 <br> (0.13) | -0.28 <br> (0.11) |
| $F F_{t-5}$ | 0.01 <br> (0.40) | 0.25 <br> (0.13) | 0.28 <br> (0.10) |
| $F F_{t-6}$ | 0.47 <br> (0.26) | -0.27 <br> (0.08) | -0.24 <br> (0.07) |
| Intercept | 1.15 <br> (0.54) | 0.22 <br> (0.18) | -0.33 <br> (0.14) |

**Referenced equations:**

$$
\widehat{\boldsymbol{V}}_{\widehat{a}}^{0}=\widehat{\Sigma} \otimes\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} . \tag{15.9}
$$

**Note (addendum).** Mathematical completion: In this three-variable ($m = 3$) system, each equation of the $\operatorname{VAR}(6)$ contains $mp + 1 = 19$ regressors ($18$ lagged terms plus intercept), for $K(6) = m(6m + 1) = 57$ slope/intercept parameters (plus $m(m + 1)/2 = 6$ distinct elements in $\widehat{\Sigma}$), and valid AIC comparison across $p \in \{1, \dots, 8\}$ requires estimating all eight models over the identical post-lag-8 sample (`Definition (15.12 Akaike information criterion for VAR lag selection)`). Reading the three columns of Table 15.1 as the equations $(Y_{1t}, Y_{2t}, Y_{3t}) = (\mathit{GDP}_t, \mathit{INF}_t, FF_t)$, summing $\widehat{\boldsymbol{A}}_1 + \dots + \widehat{\boldsymbol{A}}_6$ yields $\widehat{\boldsymbol{A}}(1) = \boldsymbol{I}_3 - \sum_{\ell=1}^6 \widehat{\boldsymbol{A}}_{\ell}$ with rows $(0.35, -0.09, 0.06)$, $(-0.03, 0.05, 0.02)$, and $(-0.14, -0.12, 0.10)$ ($\det\widehat{\boldsymbol{A}}(1) = 0.00406 \ne 0$), and the $18 \times 18$ estimated companion matrix $\widehat{\boldsymbol{F}}$ (`Theorem 15.7`) has maximum eigenvalue modulus $\rho(\widehat{\boldsymbol{F}}) \approx 0.9654 < 1$, confirming causal stationarity alongside strong persistence driven by the inflation and federal funds equations (own-lag sums $0.95$ and $0.90$, respectively).

**Note.** Section 15.13 Illustration. Source passage: Ch_15/Ch_15.md, lines 465-467, 497-518; manuscript p. 521-523.

---

### Example (Section 15.21 Illustration)

**Depends on:** Example (Section 15.13 Illustration), Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions), Definition (15.20 orthogonalized impulse response estimator)

**Statement.**
To illustrate we use the three-variable system from Section 15.13. We use the ordering (1) real GDP growth rate, (2) inflation rate, (3) Federal funds interest rate. We discuss the choice later when we discuss identification. We use the estimated VAR(6) and calculate the orthogonalized impulse response functions using the standard VAR estimator.

In Figure 15.1 we display the estimated orthogonalized impulse response of the GDP growth rate in response to a one standard deviation increase in the federal funds rate. Panel (a) shows the impulse response function and panel (b) the cumulative impulse response function. As we discussed earlier the interpretation of the impulse response and the cumulative impulse response depends on whether the variable enters the VAR in differences or in levels. In this case, GDP growth is the first difference of the natural logarithm. Thus panel (a) (the impulse response function) shows the effect of interest rates on the growth rate of GDP. Panel (b) (the cumulative impulse response) shows the effect on the log-level of GDP. The IRF shows that the GDP growth rate is negatively affected in the second quarter after an interest rate increase (a drop of about $0.2 \%$, non-annualized), and the negative effects continue for several quarters following. The CIRF shows the effect on the level of GDP measured as percentage changes. It shows that an interest rate increase causes GDP to fall for about 8 quarters, reducing GDP by about $0.6 \%$.

*[Figure 15.1: image not reproduced; see manuscript p. 530.]*
Figure 15.1: Response of GDP Growth to Orthogonalized Fed Funds Shock

**Note (addendum).** Mathematical completion: Because variable $1$ enters the VAR as $Y_{1t} = 100\Delta\log(\mathit{GDP}_t) = 100(\log\mathit{GDP}_t - \log\mathit{GDP}_{t-1})$, telescoping from $t - 1$ to $t + h$ gives $100\log\mathit{GDP}_{t+h} = 100\log\mathit{GDP}_{t-1} + \sum_{\ell=0}^h Y_{1,t+\ell}$, so the exact response of $100\log\mathit{GDP}_{t+h}$ to a unit structural shock $\varepsilon_{jt}$ at time $t$ is $\sum_{\ell=0}^h \operatorname{OIRF}_{1j}(\ell)$ starting at $\ell = 0$ (`Definition (15.5 cumulative and long-run impulse response)` printed-slip note). Notice why the $\ell = 1$ formula in `Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions)` nevertheless produces the exact log-level response in Figure 15.1(b): here the federal funds rate is ordered third ($j = 3$) and GDP growth first ($i = 1$), so the lower-triangular Cholesky factor $\widehat{\boldsymbol{B}}$ has contemporaneous entry $\widehat{\operatorname{OIRF}}_{13}(0) = [\boldsymbol{I}_3 \widehat{\boldsymbol{B}}]_{13} = \widehat{b}_{13} = 0$, making $\sum_{\ell=0}^h \widehat{\operatorname{OIRF}}_{13}(\ell) = \sum_{\ell=1}^h \widehat{\operatorname{OIRF}}_{13}(\ell)$ identically (whereas for a shock to GDP itself, $j = 1$, $\widehat{b}_{11} > 0$ must be included at $\ell = 0$).

**Note.** Section 15.21 Illustration. Source passage: Ch_15/Ch_15.md, lines 735-737, 743-744; manuscript p. 529-530.

---

### Example (15.23 monetary policy and aggregate supply shock identification)

**Depends on:** Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Example (Section 15.21 Illustration), Definition (15.22 forecast error decomposition)

**Statement.**
Returning to the empirical illustration it is fairly conventional to order the fed funds rate last. This allows the fed funds rate to respond to contemporeneous information about output and price growth and identifies the fed funds **policy shock** by the assumption that it does not have a contemporenous impact on the other variables. It is not clear, however, how to order the other two variables. For simplicity consider a traditional aggregate supply/aggregate demand model of the determination of output and the price level. If the aggregate supply curve is perfectly inelastic in the short run (one quarter) then output is effectively fixed (sticky) so changes in aggregate demand affect prices but not output. Changes in aggregate supply affect both output and prices. Thus we would want to order GDP first and inflation second. This choice would identify the GDP error as the **aggregate supply shock**. This is the ordering used in our example.

In contrast, suppose that the aggregate supply curve is perfectly elastic in the short run. Then prices are fixed and output is flexible. Changes in aggregate supply affect both price and output but changes in aggregate demand only affect output. In this case we would want to order inflation first and GDP second. This choice identifies the inflation error as the aggregate supply shock, the opposite case from the previous assumption!

If the choice between perfectly elastic and perfectly inelastic aggregate supply is not credible then the supply and demand shocks cannot be separately identified based on ordering alone. In this case the full set of impulse responses and error decompositions are not identified. However, a subset may be identified. In general, if the shocks can be ordered in groups then we can identify any shock for which a group has a single variable. In our example, consider the ordering (1) GDP and inflation; (2) federal funds rate. This means that the model assumes that GDP and inflation do not contemporeneously respond to interest rate movements but no other restrictions are imposed. In this case the fed funds policy shock is identified. This means that impulse responses of all three variables with respect to the policy shock are identified and similarly the forecast error composition of the effect of the fed funds shock on each variable is identified. These can be estimated by a VAR using the ordering (GDP, inflation, federal funds rate) as done in our example or using the ordering (inflation, GDP, federal funds rate). Both choices will lead to the same estimated impulse responses as described. The remaining impulse responses (responses to GDP and inflation shocks), however, will differ across these two orderings.

**Note (addendum).** Mathematical completion: The invariance of the policy-shock impulse responses and forecast error variance shares to reordering $(\mathit{GDP}, \mathit{INF})$ before $FF$ is an instance of a general block-Cholesky theorem (Christiano, Eichenbaum, and Evans (1999, Proposition 4.1)). Partition $Y_t = (Y_{1t}^{\prime}, Y_{2t})^{\prime}$ where $Y_{1t} \in \mathbb{R}^{m-1}$ ($m - 1 = 2$) and $Y_{2t} \in \mathbb{R}$ is ordered last, and let $\Sigma > 0$ have blocks $\Sigma_{11}, \sigma_{12}, \sigma_{22}$ and lower-triangular Cholesky factor $\boldsymbol{B}$ with blocks $\boldsymbol{B}_{11}$, $\boldsymbol{0}$, $b_{21}^{\prime}$, and $b_{22} > 0$. Expanding $\boldsymbol{B}\boldsymbol{B}^{\prime} = \Sigma$ gives $\boldsymbol{B}_{11}\boldsymbol{B}_{11}^{\prime} = \Sigma_{11}$, $b_{21} = \boldsymbol{B}_{11}^{-1}\sigma_{12}$, and $b_{22} = (\sigma_{22} - \sigma_{12}^{\prime}\Sigma_{11}^{-1}\sigma_{12})^{1/2} > 0$ (since $b_{21}^{\prime}b_{21} = \sigma_{12}^{\prime}\boldsymbol{B}_{11}^{-1\prime}\boldsymbol{B}_{11}^{-1}\sigma_{12} = \sigma_{12}^{\prime}\Sigma_{11}^{-1}\sigma_{12}$). Now transform $Y_t$ to $\widetilde{Y}_t = \boldsymbol{P}Y_t$ via $\boldsymbol{P} = \operatorname{diag}(\boldsymbol{Q}_1, 1)$ for *any* orthogonal matrix $\boldsymbol{Q}_1 \in O(m - 1)$ (in particular the $2 \times 2$ swap matrix permuting $\mathit{GDP}$ and $\mathit{INF}$). By equivariance of OLS and Wold projections, $\widetilde{\Theta}_h = \boldsymbol{P}\Theta_h\boldsymbol{P}^{\prime}$ and $\widetilde{\Sigma} = \boldsymbol{P}\Sigma\boldsymbol{P}^{\prime}$, whose $(m, m)$ Schur complement is $\sigma_{22} - (\boldsymbol{Q}_1\sigma_{12})^{\prime}(\boldsymbol{Q}_1\Sigma_{11}\boldsymbol{Q}_1^{\prime})^{-1}(\boldsymbol{Q}_1\sigma_{12}) = \sigma_{22} - \sigma_{12}^{\prime}\Sigma_{11}^{-1}\sigma_{12} = b_{22}^2$; hence the $m$-th column of $\widetilde{\boldsymbol{B}} = \operatorname{chol}(\widetilde{\Sigma})$ is identically $\widetilde{b}_m = (0, \dots, 0, b_{22})^{\prime} = \boldsymbol{P}b_m$. Mapping the $m$-th structural response back to the original variable ordering yields $\boldsymbol{P}^{\prime}\widetilde{\Theta}_h\widetilde{b}_m = \boldsymbol{P}^{\prime}(\boldsymbol{P}\Theta_h\boldsymbol{P}^{\prime})(\boldsymbol{P}b_m) = \Theta_h b_m = b_{22}\Theta_h \boldsymbol{e}_m$ (and similarly $\varepsilon_{mt} = b_{22}^{-1}(e_{mt} - \sigma_{12}^{\prime}\Sigma_{11}^{-1}e_{1t})$ and $\mathrm{FE}_{im}(h)$), which are algebraically identical in population and in every finite OLS sample across all permutations or rotations of $Y_{1t}$.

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

**Note (addendum).** Mathematical completion: Over the monthly sample `1973m2-2007m12` ($419$ monthly observations), Kilian's $m = 3$, $p = 24$ specification estimates $K(24) = 3(3 \times 24 + 1) = 219$ slope/intercept parameters on $n = 419 - 24 = 395$ effective observations ($73$ regressors per equation), compared with $K(4) = 39$ parameters for $p = 4$. Entering global oil production negatively replaces $Y_t$ by $\widetilde{Y}_t = \boldsymbol{S}Y_t$ with $\boldsymbol{S} = \operatorname{diag}(-1, 1, 1)$ ($\boldsymbol{S}^2 = \boldsymbol{I}_3$): then $\widetilde{e}_t = \boldsymbol{S}e_t$, $\widetilde{\Theta}_h = \boldsymbol{S}\Theta_h\boldsymbol{S}$, and $\widetilde{\Sigma} = \boldsymbol{S}\Sigma\boldsymbol{S}$. Notice that $\boldsymbol{S}\operatorname{chol}(\Sigma)$ would have negative $(1, 1)$ entry $-b_{11} < 0$, violating `Definition (A.16 Cholesky decomposition)`; instead, post-multiplying by $\boldsymbol{S}$ gives $\operatorname{chol}(\widetilde{\Sigma}) = \boldsymbol{S}\operatorname{chol}(\Sigma)\boldsymbol{S}$ (lower triangular with positive diagonal $(b_{11}, b_{22}, b_{33})$), so $\widetilde{\varepsilon}_t = \boldsymbol{S}\varepsilon_t = (-\varepsilon_{1t}, \varepsilon_{2t}, \varepsilon_{3t})^{\prime}$ and $\widetilde{\operatorname{OIRF}}(h) = \widetilde{\Theta}_h \operatorname{chol}(\widetilde{\Sigma}) = \boldsymbol{S}\Theta_h\operatorname{chol}(\Sigma)\boldsymbol{S}$, which flips the sign of column $1$ for variables $2$ and $3$ (redefining a positive unit shock $\widetilde{\varepsilon}_{1t} = +1$ as a supply *disruption* $\varepsilon_{1t} = -1$) while leaving columns $2$ and $3$ of rows $2$ and $3$ unchanged.

**Note.** Section 15.24 Oil Price Shocks. Source passage: Ch_15/Ch_15.md, lines 820-834, 840-841; manuscript p. 532-534.

**Note (references).** (1) Kilian, Lutz (2009): “Not all oil price shocks are alike: Disentangling demand and supply shocks in the crude oil market,” *American Economic Review*, 99, 1053-1069. · [DOI 10.1257/aer.99.3.1053](https://doi.org/10.1257/aer.99.3.1053)

---

### Example (15.25 Blanchard and Perotti 2002 fiscal SVAR)

**Depends on:** Definition (15.12 Akaike information criterion for VAR lag selection), Definition (15.25 structural VAR with short-run restrictions and structural IRF)

**Statement.**
We will illustrate by using a simplified version of the model employed by Blanchard and Perotti (2002) who were interested in decomposing the effects of government spending and taxes on GDP. They proposed a three-variable system consisting of real government spending (net of transfers), real tax revenues (including transfer payments as negative taxes), and real GDP. All variables are measured in logs. They start with the restrictions $a_{21}=a_{12}=b_{31}=b_{32}=b_{13}=b_{23}=0$, or

$$
\boldsymbol{A}=\left[\begin{array}{ccc}
1 & 0 & a_{13} \\
0 & 1 & a_{23} \\
a_{31} & a_{32} & 1
\end{array}\right], \quad \boldsymbol{B}=\left[\begin{array}{ccc}
b_{11} & b_{12} & 0 \\
b_{21} & b_{22} & 0 \\
0 & 0 & b_{33}
\end{array}\right] .
$$

This is done so that that the relationship between the shocks $\varepsilon_{1 t}$ and $\varepsilon_{2 t}$ is treated as reduced-form but the coefficients in the $\boldsymbol{A}$ matrix can be interpreted as contemporeneous elasticities between the variables. For example, $a_{23}$ is the within-quarter elasticity of tax revenue with respect to GDP, $a_{31}$ is the within-quarter elasticity of GDP with respect to government spending, etc.

We just described six restrictions while nine are required for identification. Blanchard and Perotti (2002) made a strong case for two additional restrictions. First, the within-quarter elasticity of government spending with respect to GDP is zero, $a_{13}=0$. This is because government fiscal policy does not (and cannot) respond to news about GDP within the same quarter. Since the authors defined government spending as net of transfer payments there is no "automatic stabilizer" component of spending. Second, the within-quarter elasticity of tax revenue with respect to GDP can be estimated from existing microeconometric studies. The authors survey the available literature and set $a_{23}=-2.08$. To fully identify the model we need one final restriction. The authors argue that there is no clear case for any specific restriction, and so impose a recursive $\boldsymbol{B}$ matrix (setting $b_{12}=0$ ) and experiment with the alternative $b_{21}=0$, finding that the two specifications are near-equivalent since the two shocks are nearly uncorrelated. In summary the estimated model takes the form

$$
\boldsymbol{A}=\left[\begin{array}{ccc}
1 & 0 & 0 \\
0 & 1 & -2.08 \\
a_{31} & a_{32} & 1
\end{array}\right], \quad \boldsymbol{B}=\left[\begin{array}{ccc}
b_{11} & 0 & 0 \\
b_{21} & b_{22} & 0 \\
0 & 0 & b_{33}
\end{array}\right] .
$$

Blanchard and Perotti (2002) make use of both matrices $\boldsymbol{A}$ and $\boldsymbol{B}$. Other authors use either the simpler structure $\boldsymbol{A} e_{t}=\varepsilon_{t}$ or $e_{t}=\boldsymbol{B} \varepsilon_{t}$. In general, either of the two simpler structures are simpler to compute and interpret.

We replicate a simplified version of Blanchard-Perotti (2002). We use ${ }^{2}$ quarterly variables from FRED-QD for 1959-2017: real GDP (*gdpc1*), real tax revenue (*fgrecptx*), and real government spending (*gcec1*), all in natural logarithms. Using the AIC for lag length selection we estimate VARs from one to eight lags and select a VAR(5). The model also includes a linear and quadratic function of time ${ }^{3}$. In Figure 15.3 we display the estimated structural impulse responses of GDP with respect to government spending (panel (a)) and tax shocks (panel (b)). The estimated impulse responses are similar to those reported by Blanchard-Perotti.

*[Figure 15.3: image not reproduced; see manuscript p. 536.]*
Figure 15.3: Response of GDP to Government Spending and Tax Shocks

In panel (a) we see that the effect of a 1\% government spending shock on GDP is positive, small (around 0.2\%), but persistent, remaining stable at 0.2\% for four years. In panel (b) we see that the effect of a 1\% tax revenue shock is quite different. The effect on GDP is negative and persistent, and more substantial than the effect of a spending shock, reaching about -0.5\% at six quarters. Together, the impulse response estimates show that changes in government spending and tax revenue have meaningful economic impacts. Increased spending has a positive effect on GDP while increased taxes has a negative effect.

The Blanchard-Perotti (2002) paper is an excellent example of how credible exclusion restrictions can be used to identify a non-recursive structural system to help answer an important economic question. The within-quarter exogeneity of government spending is compelling and the use of external information to fix the elasticity of tax revenue with respect to GDP is clever.

**Referenced equations:**

$$
\boldsymbol{A} e_{t}=\boldsymbol{B} \varepsilon_{t} \tag{15.21}
$$

$$
\boldsymbol{A}=\left[\begin{array}{ccc}
1 & a_{12} & a_{13} \\
a_{21} & 1 & a_{23} \\
a_{31} & a_{32} & 1
\end{array}\right], \quad \boldsymbol{B}=\left[\begin{array}{lll}
b_{11} & b_{12} & b_{13} \\
b_{21} & b_{22} & b_{23} \\
b_{31} & b_{32} & b_{33}
\end{array}\right] . \tag{15.22}
$$

$$
\boldsymbol{A} \Sigma \boldsymbol{A}^{\prime}=\boldsymbol{B} \boldsymbol{B}^{\prime} . \tag{15.23}
$$

**Note (addendum).** Mathematical completion: Under $\Sigma = (\sigma_{ij})_{1 \le i,j \le 3} > 0$, $\det\boldsymbol{A} = 1 + 2.08 a_{32} \ne 0$, and sign normalizations $b_{11}, b_{22}, b_{33} > 0$, the six free parameters $(b_{11}, b_{21}, b_{22}, a_{31}, a_{32}, b_{33})$ in the estimated Blanchard-Perotti matrices $\boldsymbol{A}$ and $\boldsymbol{B}$ are **globally uniquely identified** in closed form from $\boldsymbol{A}\Sigma\boldsymbol{A}^{\prime} = \boldsymbol{B}\boldsymbol{B}^{\prime}$ (15.23) (`Procedure (15.26 sequential IV check for SVAR identification)`): row 1 gives $e_{1t} = b_{11}\varepsilon_{1t}$ so $b_{11} = \sqrt{\sigma_{11}} > 0$ and $\varepsilon_{1t} = e_{1t}/b_{11}$; row 2 sets $w_{2t} := e_{2t} - 2.08 e_{3t} = b_{21}\varepsilon_{1t} + b_{22}\varepsilon_{2t}$, giving $b_{21} = \mathbb{E}[w_{2t}\varepsilon_{1t}] = (\sigma_{21} - 2.08\sigma_{31})/\sqrt{\sigma_{11}}$ and $b_{22} = (\operatorname{var}[w_{2t}] - b_{21}^2)^{1/2} > 0$ (strictly positive since $(e_{1t}, w_{2t})$ are linearly independent under $\Sigma > 0$); and row 3 ($e_{3t} = -a_{31}e_{1t} - a_{32}e_{2t} + b_{33}\varepsilon_{3t}$) is identified by IV of $e_{3t}$ on $(e_{1t}, e_{2t})$ using $(e_{1t}, w_{2t})$, whose $2 \times 2$ relevance determinant equals $\det\mathbb{E}[(e_{1t}, w_{2t})^{\prime}(e_{1t}, e_{2t})] = b_{11}^2 b_{22}^2 / (1 + 2.08 a_{32}) \ne 0$, yielding unique $(a_{31}, a_{32})$ and $b_{33} = (\operatorname{var}[e_{3t} + a_{31}e_{1t} + a_{32}e_{2t}])^{1/2} > 0$. Regarding Footnote 3, by `Theorem 3.2` (FWL), including $(1, t, t^2)$ directly in the $\operatorname{VAR}(5)$ is algebraically identical in finite samples to first regressing $Y_t$ *and each lag vector $Y_{t-\ell}$ ($\ell = 1, \dots, 5$) separately* on $(1, t, t^2)$ over the estimation window $t = 1, \dots, n$, whereas detrending the single raw series once over $t = -4, \dots, n$ prior to forming lags differs by $O_p(n^{-1})$ endpoint terms and is asymptotically equivalent.

**Note.** Footnotes 2 and 3 note that the FRED-QD series (*gdpc1*, *fgrecptx*, *gcec1*) are similar to but not identical to those used by Blanchard and Perotti (2002), and that including a linear and quadratic time trend in the VAR is equivalent by the Frisch-Waugh-Lovell theorem to the authors' quadratic detrending. Section 15.25 Structural VARs. Source passage: Ch_15/Ch_15.md, lines 881-911, 935-942; manuscript p. 535-537.

**Note (references).** (1) Blanchard, Olivier and Roberto Perotti (2002): “An empirical characterization of the dynamic effects of changes in government spending and taxes on output,” *Quarterly Journal of Economics*, 117, 1329-1368. · [DOI 10.1162/003355302320935043](https://doi.org/10.1162/003355302320935043) (2) Blanchard, Olivier Jean and Roberto Perotti (2002): “An empirical characterization of the dynamic effects of changes in government spending and taxes on output,” *Quarterly Journal of Economics*, 117, 1329-1368. · [DOI 10.1162/003355302320935043](https://doi.org/10.1162/003355302320935043)

---

### Example (15.26 Keating 1992 four-variable SVAR identification)

**Depends on:** Definition (15.25 structural VAR with short-run restrictions and structural IRF), Procedure (15.26 sequential IV check for SVAR identification)

**Statement.**
Consider another example based on Keating (1992). He estimated a four-variable system with prices, the fed funds rate, M2, and GDP. His model for the errors takes the form $\boldsymbol{A} e_{t}=\varepsilon_{t}$. Written out explicitly:

$$
\begin{aligned}
e_{P} & =\varepsilon_{A S} \\
e_{F F} & =a_{23} e_{M}+\varepsilon_{M S} \\
e_{M} & =a_{31}\left(e_{P}+e_{G D P}\right)+a_{32} e_{F F}+\varepsilon_{M D} \\
e_{G D P} & =a_{41} e_{P}+a_{42} e_{F F}+a_{43} e_{M}+\varepsilon_{I S}
\end{aligned}
$$

where the four shocks are "aggregate supply", "money supply", "money demand", and "I-S". This structure can be based on the following assumptions: An elastic short-run aggregate supply curve (prices do not respond within a quarter); a simple monetary supply policy (the fed funds rate only responds within quarter to the money supply); money demand only responds to nominal output (log price plus log real output) and fed funds rate within a quarter; and unrestricted I-S curve.

To analyze conditions for identification we start by checking the order condition. There are 10 coefficients in the system (including the four variances), which equals $m(m+1) / 2$ because $m=4$. Thus the order condition is exactly satisfied.

We check the equations for identification. We start with the first equation. It has no coefficients so is identified and thus so is $\varepsilon_{A S}$. The second equation has one coefficient. We can use $\varepsilon_{A S}$ as an instrument because it is uncorrelated with $\varepsilon_{M S}$. The relevance condition will hold if $\varepsilon_{A S}$ is correlated with $e_{M}$. From the third equation we see that this will hold if $a_{31} \neq 0$. Given this assumption $a_{23}$ and $\varepsilon_{M S}$ are identified. The third equation has two coefficients so we can use $\left(\varepsilon_{A S}, \varepsilon_{M S}\right)$ as instruments because they are uncorrelated with $\varepsilon_{M D} . \varepsilon_{M S}$ is correlated with $e_{F F}$ and $\varepsilon_{A S}$ is correlated with $e_{P}$. Thus the relevance condition is satisfied. The final equation has three coefficients so we use ( $\varepsilon_{A S}, \varepsilon_{M S}, \varepsilon_{M D}$ ) as instruments. They are uncorrelated with $\varepsilon_{I S}$ and correlated with the variables ( $e_{P}, e_{F F}, e_{M}$ ) so this equation is identified.

We find that the system is identified if $a_{31} \neq 0$. This requires that money demand responds to nominal GDP which is a prediction from standard monetary economics. This condition seems reasonable. Regardless, the point of this exercise is to determine specific conditions for identification and articulate them in your analysis.

**Referenced equations:**

$$
\boldsymbol{A} e_{t}=\boldsymbol{B} \varepsilon_{t} \tag{15.21}
$$

**Note (addendum).** Mathematical completion: Solving the simultaneous $4 \times 4$ system $\boldsymbol{A}e_t = \varepsilon_t$ explicitly reveals two additional identification conditions omitted in the text's informal inspection. Ordering $e_t = (e_P, e_{FF}, e_M, e_{GDP})^{\prime}$ and $\varepsilon_t = (\varepsilon_{AS}, \varepsilon_{MS}, \varepsilon_{MD}, \varepsilon_{IS})^{\prime}$ with $\Sigma_{\varepsilon} = \operatorname{diag}(\sigma_{AS}^2, \sigma_{MS}^2, \sigma_{MD}^2, \sigma_{IS}^2) > 0$ ($\Sigma = \boldsymbol{A}^{-1}\Sigma_{\varepsilon}\boldsymbol{A}^{-1\prime} > 0$), cofactor expansion gives $\det\boldsymbol{A} = 1 - a_{32}a_{23} - a_{31}(a_{42}a_{23} + a_{43})$, so **invertibility of $\boldsymbol{A}$ first requires $\det\boldsymbol{A} \ne 0$**. Next, check the sequential IV rank conditions (`Procedure (15.26 sequential IV check for SVAR identification)`): (1) Equation 1 identifies $\varepsilon_{AS} = e_P$ directly. (2) In Equation 2 ($e_{FF} = a_{23}e_M + \varepsilon_{MS}$), substituting $e_P = \varepsilon_{AS}$, $e_{FF} = a_{23}e_M + \varepsilon_{MS}$, and $e_{GDP} = a_{41}\varepsilon_{AS} + (a_{42}a_{23} + a_{43})e_M + a_{42}\varepsilon_{MS} + \varepsilon_{IS}$ into Equation 3 gives $(\det\boldsymbol{A})e_M = a_{31}(1 + a_{41})\varepsilon_{AS} + (a_{32} + a_{31}a_{42})\varepsilon_{MS} + \varepsilon_{MD} + a_{31}\varepsilon_{IS}$; thus $\operatorname{cov}(\varepsilon_{AS}, e_M) = (\det\boldsymbol{A})^{-1}a_{31}(1 + a_{41})\sigma_{AS}^2$, so instrument relevance for $a_{23}$ requires **both $a_{31} \ne 0$ and $1 + a_{41} \ne 0$** (if $a_{41} = -1$, an aggregate supply shock raises $e_P$ by $1$ and lowers $e_{GDP}$ by $1$, leaving nominal output $e_P + e_{GDP}$ unchanged and rendering $\varepsilon_{AS}$ uncorrelated with $e_M$). (3) In Equation 3 ($e_M = a_{31}(e_P + e_{GDP}) + a_{32}e_{FF} + \varepsilon_{MD}$), the $2 \times 2$ instrument-regressor covariance matrix $\mathbb{E}[(e_P + e_{GDP}, e_{FF})^{\prime}(\varepsilon_{AS}, \varepsilon_{MS})]$ equals $\boldsymbol{M}_3 \operatorname{diag}(\sigma_{AS}^2, \sigma_{MS}^2)$ where direct calculation gives $\det\boldsymbol{M}_3 = (1 + a_{41})/\det\boldsymbol{A}$, so Equation 3 is identified if and only if **$1 + a_{41} \ne 0$** (and $\det\boldsymbol{A} \ne 0$). (4) In Equation 4, $\mathbb{E}[(e_P, e_{FF}, e_M)^{\prime}(\varepsilon_{AS}, \varepsilon_{MS}, \varepsilon_{MD})] = [\boldsymbol{A}^{-1}]_{1:3,1:3}\operatorname{diag}(\sigma_{AS}^2, \sigma_{MS}^2, \sigma_{MD}^2)$, whose leading $3 \times 3$ inverse minor by Jacobi's complementary minor identity (Horn and Johnson (2012, Section 0.8.4)) has determinant $A_{44}/\det\boldsymbol{A} = 1/\det\boldsymbol{A} \ne 0$. Hence under $\Sigma_{\varepsilon} > 0$, Keating's SVAR is globally identified if and only if $\det\boldsymbol{A} = 1 - a_{32}a_{23} - a_{31}(a_{42}a_{23} + a_{43}) \ne 0$, $a_{31} \ne 0$, and $a_{41} \ne -1$.

**Note.** Section 15.26 Identification of Structural VARs. Source passage: Ch_15/Ch_15.md, lines 966-983; manuscript p. 537-538.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Keating, John W. (1992): “Structural approaches to vector autoregressions,” *Federal Reserve Bank of St. Louis Review*, 74, 37-57. · [DOI 10.20955/r.74.37-57](https://doi.org/10.20955/r.74.37-57)

---

### Example (Section 15.28 Blanchard and Quah 1989 Illustration)

**Depends on:** Definition (15.12 Akaike information criterion for VAR lag selection), Definition (15.22 forecast error decomposition), Definition (15.27 structural VAR with long-run restrictions)

**Statement.**
As we described in the previous section, Blanchard and Quah (1989) estimated a bivariate VAR in GDP growth and the unemployment rate assuming that the the structural shocks are aggregate supply and aggregate demand imposing that that the long-run response of GDP with respect to aggregate demand is zero. Their original application used U.S. data for 1950-1987. We revisit using FRED-QD (1959-2017). While Blanchard and Quah used a VAR(8) model the AIC selects a VAR(3). We use a VAR(4). To ease the interpretation of the impulse responses the unemployment rate is entered negatively (multiplied by -1) so that both series are pro-cyclical and positive shocks increase output. Blanchard and Quah used a careful detrending method; instead we including a linear time trend in the estimated VAR.

The fitted reduced form model coefficients satisfy

$$
\widehat{\boldsymbol{A}}(1)=\boldsymbol{I}_{m}-\sum_{j=1}^{4} \widehat{\boldsymbol{A}}_{j}=\left(\begin{array}{cc}
0.42 & 0.05 \\
-0.15 & 0.04
\end{array}\right)
$$

and the residual covariance matrix is

$$
\widehat{\Sigma}=\left(\begin{array}{ll}
0.531 & 0.095 \\
0.095 & 0.053
\end{array}\right) .
$$

We calculate

$$
\begin{gathered}
\widehat{\boldsymbol{C}}=\operatorname{chol}\left(\widehat{\boldsymbol{A}}(1)^{-1} \widehat{\Sigma} \widehat{\boldsymbol{A}}(1)^{-1 \prime}\right)=\left(\begin{array}{cc}
1.00 & 0 \\
4.75 & 5.42
\end{array}\right) \\
\widehat{\boldsymbol{B}}=\widehat{\boldsymbol{A}}(1) \widehat{\boldsymbol{C}}=\left(\begin{array}{ll}
0.67 & 0.28 \\
0.05 & 0.23
\end{array}\right) .
\end{gathered}
$$

Examining $\widehat{\boldsymbol{B}}$, the unemployment rate is contemporeneously mostly affected by the aggregate demand shock, while GDP growth is affected by both shocks.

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
\boldsymbol{C}=\left[\begin{array}{cc}
c_{11} & 0 \\
c_{21} & c_{22}
\end{array}\right] . \tag{15.24}
$$

$$
\boldsymbol{C} \boldsymbol{C}^{\prime}=\boldsymbol{A}(1)^{-1} \boldsymbol{B} \boldsymbol{B}^{\prime} \boldsymbol{A}(1)^{-1 \prime}=\boldsymbol{A}(1)^{-1} \Sigma \boldsymbol{A}(1)^{-1 \prime} . \tag{15.25}
$$

**Note (addendum).** Mathematical completion: From the displayed rounded matrices $\widehat{\boldsymbol{A}}(1)$ and $\widehat{\Sigma}$, $\det\widehat{\boldsymbol{A}}(1) = (0.42)(0.04) - (0.05)(-0.15) = 0.0243 > 0$, confirming invertibility of $\widehat{\boldsymbol{A}}(1)$ while highlighting how close $\widehat{\boldsymbol{A}}(1)$ is to singularity due to high persistence of the (negated) unemployment rate ($\widehat{A}_{22}(1) = 0.04$): evaluating $\operatorname{chol}(\widehat{\boldsymbol{A}}(1)^{-1}\widehat{\Sigma}\widehat{\boldsymbol{A}}(1)^{-1\prime})$ at the two-decimal rounded inputs gives $\widehat{c}_{11} = 1.01, \widehat{c}_{21} = 4.96, \widehat{c}_{22} = 5.63$ (and $\widehat{\boldsymbol{B}}$ with rows $(0.67, 0.28)$ and $(0.05, 0.23)$), matching the printed $\widehat{c}_{11} = 1.00, \widehat{c}_{21} = 4.75, \widehat{c}_{22} = 5.42$ up to two-digit pre-inversion rounding of $\widehat{\boldsymbol{A}}(1)$ because $\|\widehat{\boldsymbol{A}}(1)^{-1}\|_2 \approx 20.1$ magnifies $0.005$ rounding perturbations by an order of magnitude—the exact ill-conditioning mechanism responsible for the wide bootstrap confidence bands in Figures 15.4 and 15.5 (Kilian and Lütkepohl (2017, Section 10.1)). Note also that negating unemployment ($\widetilde{Y}_t = \boldsymbol{S}Y_t$, $\boldsymbol{S} = \operatorname{diag}(1, -1)$) replaces $\boldsymbol{A}(1)^{-1}\Sigma\boldsymbol{A}(1)^{-1\prime}$ by $\boldsymbol{S}\boldsymbol{\Omega}_{\mathrm{LR}}\boldsymbol{S}$, whose positive-diagonal Cholesky factor is $\boldsymbol{S}\boldsymbol{C}\boldsymbol{S}$ (preserving $c_{12} = 0$ and flipping the sign of $c_{21}$ and of the second shock $\widetilde{\varepsilon}_{2t} = -\varepsilon_{2t}$ so positive demand shocks lower unemployment).

**Note.** Section 15.28 Blanchard and Quah (1989) Illustration. Source passage: Ch_15/Ch_15.md, lines 1050-1096, 1134-1135; manuscript p. 540-542.

**Note (references).** (1) Blanchard, Olivier Jean and Danny Quah (1989): “The dynamic effects of aggregate demand and supply disturbances,” *American Economic Review*, 79, 655-673. · [Working-paper DOI 10.3386/w2737](https://doi.org/10.3386/w2737) (2) Kilian, Lutz and Helmut Lütkepohl: (2017): *Structural Vector Autoregressive Analysis*, Cambridge University Press. · [DOI 10.1017/9781108164818](https://doi.org/10.1017/9781108164818)
