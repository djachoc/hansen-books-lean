[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.3 differences and growth rates)

**Depends on:** Definition (14.1 time series and frequency)

**Statement.**
The first difference of a series $Y _ {t}$ is

$$
    \Delta Y _ {t}=Y _ {t}-Y _ {t-1} .
$$

The second difference is

$$
    \Delta^{2} Y _ {t}=\Delta Y _ {t}-\Delta Y _ {t-1} .
$$

Higher-order differences can be defined similarly but are not used in practice. The annual, or year-on-year, change of a series $Y _ {t}$ with frequency $s$ is

$$
    \Delta _ {s} Y _ {t}=Y _ {t}-Y _ {t-s} .
$$

There are several methods to calculate growth rates. The one-period growth rate is the percentage change from period $t-1$ to period $t$ :

$$
    Q _ {t}=100\left(\frac{\Delta Y _ {t}}{Y _ {t-1}}\right)=100\left(\frac{Y _ {t}}{Y _ {t-1}}-1\right) . \qquad (14.1)
$$

The multiplication by 100 is not essential but scales $Q _ {t}$ so that it is a percentage. This is the transformation used for the plots in Figures 14.2(b)-(d). For quarterly data, $Q _ {t}$ is the quarterly growth rate. For monthly data, $Q _ {t}$ is the monthly growth rate.

For non-annual data the one-period growth rate (14.1) may be unappealing for interpretation. Consequently, statistical agencies commonly report "annualized" growth rates which is the annual growth which would occur if the one-period growth rate is compounded for a full year. For a series with frequency $s$ the annualized growth rate is

$$
    A _ {t}=100\left(\left(\frac{Y _ {t}}{Y _ {t-1}}\right)^{s}-1\right) . \qquad (14.2)
$$

Notice that $A _ {t}$ is a nonlinear function of $Q _ {t}$.

Year-on-year growth rates are

$$
    G _ {t}=100\left(\frac{\Delta _ {s} Y _ {t}}{Y _ {t-s}}\right)=100\left(\frac{Y _ {t}}{Y _ {t-s}}-1\right) .
$$

These do not need annualization.

Growth rates are closely related to logarithmic transformations. For small growth rates, $Q _ {t}, A _ {t}$ and $G _ {t}$ are approximately first differences in logarithms:

$$
    \begin{aligned}
    Q _ {t} & \simeq 100 \Delta \log Y _ {t} \cr
    A _ {t} & \simeq s \times 100 \Delta \log Y _ {t} \cr
    G _ {t} & \simeq 100 \Delta _ {s} \log Y _ {t} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Well-posedness of the logarithmic transformation $\log Y _ t$ and log difference $\Delta \log Y _ t = \log Y _ t - \log Y _ {t-1}$ in $ℝ$ requires strict positivity $Y _ t \gt 0$ $ℙ$-a.s. for all $t$ (hence macroeconomic series taking zero or negative values, such as net exports or real interest rates, cannot be log-differenced). For $Y _ t, Y _ {t-1} \gt 0$, write the exact one-period net simple return as $r _ t := (Y _ t - Y _ {t-1})/Y _ {t-1} \gt -1$, so $\Delta \log Y _ t = \log(1 + r _ t)$; by second-order Taylor expansion of $\log(1 + u)$ around $u = 0$, there exists $\xi _ t$ between ${0}$ and $r _ t$ such that $\log(1 + r _ t) - r _ t = -\frac{1}{2}\frac{r _ t^2}{(1 + \xi _ t)^2}$, yielding the explicit deterministic error bound $\vert\Delta \log Y _ t - r _ t\vert \le \frac{r _ t^2}{2\min(1, (1 + r _ t)^2)}$ (and in percentage units $\vert100\Delta \log Y _ t - 100 r _ t\vert \le \frac{50 r _ t^2}{\min(1, (1 + r _ t)^2)}$). Unlike simple percentage changes, log differences satisfy exact additive telescoping across $k \ge 1$ periods, $\Delta _ k \log Y _ t := \log Y _ t - \log Y _ {t-k} = \sum _ {j=0}^{k-1} \Delta \log Y _ {t-j}$ (hence exact annualization $400\Delta \log Y _ t$ vs four-quarter change $100(\log Y _ t - \log Y _ {t-4}) = \frac{1}{4}\sum _ {j=0}^3 400\Delta \log Y _ {t-j}$).

**Note.** Section 14.3 Differences and Growth Rates. Source passage: Ch_14/Ch_14.md, lines 35-85; manuscript p. 446-448.
