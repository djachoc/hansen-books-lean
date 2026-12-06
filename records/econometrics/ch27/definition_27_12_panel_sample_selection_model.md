[Econometrics: records](../README.md) / [`ch27`](README.md)

### Definition (27.12 panel sample selection model)

**Depends on:** Definition (27.10 Heckman sample selection model)

**Statement.**
A panel sample selection model is

$$
    \begin{aligned}
    & Y _ {i t}^{\ast}=X _ {i t}^{\prime} \beta+u _ {i}+e _ {i t} \cr
    & S _ {i t}^{\ast}=Z _ {i t}^{\prime} \gamma+\eta _ {i}+v _ {i t} \cr
    & S _ {i t}=\mathbb{1}\left\lbrace S _ {i t}^{\ast}\gt0\right\rbrace \cr
    & Y _ {i t}=\left\lbrace\begin{array}{cc}
    Y _ {i t}^{\ast} & \text { if } S _ {i t}=1 \cr
    \text { missing } & \text { if } S _ {i t}=0
    \end{array} .\right.
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: To make Kyriazidou's (1997) $T = 2$ selection-cancellation principle exact while allowing $(u _ {i}, \eta _ {i})$ to depend arbitrarily on $W _ {i} := (X _ {i1}, X _ {i2}, Z _ {i1}, Z _ {i2})$, assume conditional time-exchangeability $(e _ {i1}, v _ {i1}, e _ {i2}, v _ {i2}) \stackrel{d}{=} (e _ {i2}, v _ {i2}, e _ {i1}, v _ {i1})$ given $(W _ {i}, u _ {i}, \eta _ {i})$ with $𝔼\vert e _ {it}\vert \lt \infty$. On $\lbrace S _ {i1} = S _ {i2} = 1\rbrace = \lbrace v _ {i1} \gt -Z _ {i1}'\gamma _ {0} - \eta _ {i},\thinspace v _ {i2} \gt -Z _ {i2}'\gamma _ {0} - \eta _ {i}\rbrace$, first-differencing removes $u _ {i}$ to give $\Delta Y _ {i} := Y _ {i1} - Y _ {i2} = \Delta X _ {i}'\beta _ {0} + (e _ {i1} - e _ {i2})$, so $𝔼[\Delta Y _ {i} \mid W _ {i}, u _ {i}, \eta _ {i}, S _ {i1} = S _ {i2} = 1] = \Delta X _ {i}'\beta _ {0} + \Lambda _ {1}(Z _ {i1}'\gamma _ {0} + \eta _ {i}, Z _ {i2}'\gamma _ {0} + \eta _ {i}; W _ {i}, u _ {i}, \eta _ {i}) - \Lambda _ {2}(Z _ {i1}'\gamma _ {0} + \eta _ {i}, Z _ {i2}'\gamma _ {0} + \eta _ {i}; W _ {i}, u _ {i}, \eta _ {i})$ where $\Lambda _ {t}(a _ {1}, a _ {2}; \cdot) := 𝔼[e _ {it} \mid \cdot, v _ {i1} \gt -a _ {1}, v _ {i2} \gt -a _ {2}]$. Conditional exchangeability implies $\Lambda _ {1}(a, a; \cdot) = \Lambda _ {2}(a, a; \cdot)$ for every $a \in ℝ$, so whenever $\Delta Z _ {i}'\gamma _ {0} := (Z _ {i1} - Z _ {i2})'\gamma _ {0} = 0$, both arguments equal $Z _ {i1}'\gamma _ {0} + \eta _ {i}$ and the selection bias cancels identically regardless of $\eta _ {i}$. Because $\lbrace\Delta Z _ {i}'\gamma _ {0} = 0\rbrace$ has probability zero for continuous $\Delta Z _ {i}'\gamma _ {0}$, kernel-weighted least squares with weights $h _ {n}^{-1}K(\Delta Z _ {i}'\widehat{\gamma}/h _ {n})$ ($h _ {n} \to 0$, $nh _ {n} \to \infty$, using a $\sqrt{n}$-consistent scale-normalized first-step estimator $\widehat{\gamma}$) converges at the nonparametric one-dimensional kernel rate $\sqrt{nh _ {n}}$ (slower than $\sqrt{n}$) and requires $𝔼[\Delta X _ {i}\Delta X _ {i}' \mid \Delta Z _ {i}'\gamma _ {0} = 0, S _ {i1} = S _ {i2} = 1] \gt 0$, i.e., time-varying variation in $\Delta X _ {i}$ not collinear with $\Delta Z _ {i}'\gamma _ {0}$ (Kyriazidou (1997, Theorem 1)).

**Note.** Kyriazidou (1997) estimates $\gamma$ up to scale from the binary panel selection equation and then estimates $\beta$ by kernel-weighted least squares on observations selected in both periods with weights depending on $(Z _ {i1} - Z _ {i2})'\widehat{\gamma}$. Section 27.12 Panel Data. Source passage: Ch_27/Ch_27.md, lines 556-568; manuscript p. 867.

**Note (references).** (1) Kyriazidou, Ekaterini (1997): “Estimation of a panel data sample selection model,” *Econometrica*, 65, 1335-1364. · [DOI 10.2307/2171739](https://doi.org/10.2307/2171739)
