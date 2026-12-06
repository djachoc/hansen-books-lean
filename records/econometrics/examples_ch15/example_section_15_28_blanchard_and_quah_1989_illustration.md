[Econometrics: records](../README.md) / [`examples_ch15`](README.md)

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
