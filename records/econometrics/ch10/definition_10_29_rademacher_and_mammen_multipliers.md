[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.29 Rademacher and Mammen multipliers)

**Depends on:** Definition (10.29 wild bootstrap)

**Statement.**
Two distributions have been proposed for the auxilary variables $\xi _ {i}^{\ast}$ both of which are two-point discrete distributions. The first are **Rademacher** random variables which satisfy $ℙ\left[\xi^{\ast}=1\right]=\frac{1}{2}$ and $ℙ\left[\xi^{\ast}=-1\right]= \frac{1}{2}$. The second is the Mammen (1993) two-point distribution

$$
    \begin{aligned}
    & ℙ\left[\xi^{\ast}=\frac{1+\sqrt{5}}{2}\right]=\frac{\sqrt{5}-1}{2 \sqrt{5}} \cr
    & ℙ\left[\xi^{\ast}=\frac{1-\sqrt{5}}{2}\right]=\frac{\sqrt{5}+1}{2 \sqrt{5}} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Let $\varphi = \frac{1+\sqrt{5}}{2}$ and $\bar{\varphi} = \frac{1-\sqrt{5}}{2}$ ($\varphi + \bar{\varphi} = 1$, $\varphi\bar{\varphi} = -1$, $\varphi - \bar{\varphi} = \sqrt{5}$) with weights $p _ + = \frac{\sqrt{5}-1}{2\sqrt{5}} = -\frac{\bar{\varphi}}{\sqrt{5}} \approx 0.2763932$ and $p _ - = \frac{\sqrt{5}+1}{2\sqrt{5}} = \frac{\varphi}{\sqrt{5}} \approx 0.7236068$ ($p _ + + p _ - = 1$). Direct algebraic check for Mammen (1993): $𝔼[\xi^\ast] = \frac{\varphi(\sqrt{5}-1) + \bar{\varphi}(\sqrt{5}+1)}{2\sqrt{5}} = \frac{2 - 2}{2\sqrt{5}} = 0$; $𝔼[\xi^{\ast2}] = \frac{\varphi^2(-\bar{\varphi}) + \bar{\varphi}^2\varphi}{\sqrt{5}} = \frac{-\varphi\bar{\varphi}(\varphi - \bar{\varphi})}{\sqrt{5}} = 1$; $𝔼[\xi^{\ast3}] = \frac{\varphi^3(-\bar{\varphi}) + \bar{\varphi}^3\varphi}{\sqrt{5}} = \frac{-\varphi\bar{\varphi}(\varphi^2 - \bar{\varphi}^2)}{\sqrt{5}} = \varphi + \bar{\varphi} = 1$; and $𝔼[\xi^{\ast4}] = \frac{\varphi^3 - \bar{\varphi}^3}{\sqrt{5}} = \varphi^2 + \varphi\bar{\varphi} + \bar{\varphi}^2 = (\varphi + \bar{\varphi})^2 - \varphi\bar{\varphi} = 2$! By contrast, for Rademacher $\xi^\ast \in \lbrace-1, +1\rbrace$ with $p _ + = p _ - = 1/2$, $𝔼[\xi^\ast] = 0$, $𝔼[\xi^{\ast2}] = 1$, $𝔼[\xi^{\ast3}] = 0$, and $𝔼[\xi^{\ast4}] = 1$ (uniquely matching fourth moments while having zero conditional kurtosis variance $\mathop{\mathrm{var}}\nolimits^\ast(\xi^{\ast2}) = 0$).

**Note.** Section 10.29 Wild Bootstrap. Source passage: Ch_10/Ch_10.md, lines 1561-1568; manuscript p. 296.

**Note (references).** (1) Mammen, Enno (1993): “Bootstrap and wild bootstrap for high dimensional linear models,” *Annals of Statistics*, 21, 255-285. · [DOI 10.1214/aos/1176349025](https://doi.org/10.1214/aos/1176349025)
