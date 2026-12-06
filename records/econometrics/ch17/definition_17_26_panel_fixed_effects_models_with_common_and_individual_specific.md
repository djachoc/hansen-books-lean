[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.26 panel fixed effects models with common and individual-specific time trends)

**Depends on:** Definition (17.7 fixed effect model), Definition (17.9 fixed effects estimator)

**Statement.**
The simplest specification is a linear time trend

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+\gamma t+u _ {i}+\varepsilon _ {i t} .
$$

For a introduction to time trends see Section 14.42. More flexible specifications (such as a quadratic) can also be used. For estimation it is appropriate to include the time trend $t$ as an element of the regressor vector $X _ {i t}$ and then apply fixed effects.

In some cases the time trends may be individual-specific. Series may be growing or declining at different rates. A linear time trend specification only extracts a common time trend. To allow for individual-specific time trends we need to include an interaction effect. This can be written as

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+\gamma _ {i} t+u _ {i}+\varepsilon _ {i t} .
$$

In a fixed effects specification the coefficients $\left(\gamma _ {i}, u _ {i}\right)$ are treated as possibly correlated with the regressors. To eliminate them from the model we treat them as unknown parameters and estimate all by least squares. By the FWL theorem the estimator for $\beta$ equals least squares of $\dot{𝒀}$ on $\dot{𝑿}$ where their elements are the residuals from the least squares regressions on a linear time trend fit separately for each individual and variable.

**Note (addendum).** Mathematical completion: (1) *Common linear trend*: In $Y _ {it} = X _ {it}^{\prime}\beta + \gamma t + u _ {i} + \varepsilon _ {it}$, identification of $(\beta, \gamma)$ requires $T _ {i} \ge 2$ for some units and $\sum _ {i=1}^{N}\dot{𝑾} _ {i}^{\prime}\dot{𝑾} _ {i} \gt 𝟎$ for $W _ {it} = (X _ {it}^{\prime}, t)^{\prime}$ (ruling out any regressor such as chronological age $\mathrm{Age} _ {it} = \mathrm{BirthYear} _ {i} + t$ whose within-unit variation $\dot{\mathrm{Age}} _ {it} = t - \bar{t} _ {i}$ is perfectly collinear with $\dot{t} _ {it}$!). (2) *Individual-specific linear trends*: In $Y _ {it} = X _ {it}^{\prime}\beta + \gamma _ {i}t + u _ {i} + \varepsilon _ {it}$, stacking $𝑮 _ {i} := [𝟏 _ {T _ {i}}, 𝒕 _ {i}] \in ℝ^{T _ {i} \times 2}$ where $𝒕 _ {i} = (t) _ {t \in S _ {i}}^{\prime}$, we have $\mathop{\mathrm{rank}}\nolimits(𝑮 _ {i}) = 2$ whenever $T _ {i} \ge 2$, and the individual detrending residual maker $𝑴 _ {𝑮 _ {i}} := 𝑰 _ {T _ {i}} - 𝑮 _ {i}(𝑮 _ {i}^{\prime}𝑮 _ {i})^{-1}𝑮 _ {i}^{\prime}$ has $\mathop{\mathrm{rank}}\nolimits(𝑴 _ {𝑮 _ {i}}) = \max(T _ {i} - 2, 0)$. Consequently, **every individual with $T _ {i} \le 2$ is completely annihilated** ($𝑴 _ {𝑮 _ {i}}𝒀 _ {i} = 𝟎$ and $𝑴 _ {𝑮 _ {i}}𝑿 _ {i} = 𝟎$ because a line fits any two points exactly!), so identification of $\beta$ requires **at least $T _ {i} \ge 3$ observed periods** for a positive fraction of individuals, $\sum _ {i: T _ {i} \ge 3}𝑿 _ {i}^{\prime}𝑴 _ {𝑮 _ {i}}𝑿 _ {i} \gt 𝟎$, and classical homoskedastic residual variance degrees of freedom $\sum _ {i=1}^{N}\max(T _ {i} - 2, 0) - k$ ($N(T - 2) - k$ in a balanced panel with $T \ge 3$, where estimating ${2}N$ incidental parameters $(u _ {i}, \gamma _ {i})$ makes naive variance estimators biased by $(T - 2)/T$!).

**Note.** Section 17.26 Time Trends. Source passage: Ch_17/Ch_17.md, lines 1315-1329; manuscript p. 629-630.
