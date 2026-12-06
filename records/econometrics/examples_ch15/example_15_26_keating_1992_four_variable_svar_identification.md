[Econometrics: records](../README.md) / [`examples_ch15`](README.md)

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
