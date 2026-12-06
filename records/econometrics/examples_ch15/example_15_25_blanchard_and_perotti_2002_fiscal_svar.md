[Econometrics: records](../README.md) / [`examples_ch15`](README.md)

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
