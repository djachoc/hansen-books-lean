[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.36 dynamic panel autoregression model)

**Depends on:** Definition (17.5 one-way error component model), Definition 17.1

**Statement.**
The workhorse dynamic model in a panel framework is the $p^{\text {th }}$-order autoregression with regressors and a one-way error component structure. This is

$$
    Y _ {i t}=\alpha _ {1} Y _ {i, t-1}+\cdots+\alpha _ {p} Y _ {i, t-p}+X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} . \qquad (17.81)
$$

where $\alpha _ {j}$ are the autoregressive coefficients, $X _ {i t}$ is a $k$ vector of regressors, $u _ {i}$ is an individual effect, and $\varepsilon _ {i t}$ is an idiosyncratic error. It is conventional to assume that the errors $u _ {i}$ and $\varepsilon _ {i t}$ are mutually independent and the $\varepsilon _ {i t}$ are serially uncorrelated and mean zero. For the present we will assume that the regressors $X _ {i t}$ are strictly exogenous (17.17). In Section 17.41 we discuss predetermined regressors.

For many illustrations we will focus on the AR(1) model

$$
    Y _ {i t}=\alpha Y _ {i, t-1}+u _ {i}+\varepsilon _ {i t} \qquad (17.82)
$$

The dynamics should be interpreted individual-by-individual. The coefficient $\alpha$ in (17.82) equals the first-order autocorrelation. When $\alpha=0$ the series is serially uncorrelated (conditional on $u _ {i}$ ). ${\alpha\gt0}$ means $Y _ {i t}$ is positively serially correlated. ${\alpha\lt0}$ means $Y _ {i t}$ is negatively serially correlated. An autoregressive unit root holds when $\alpha=1$, which means that $Y _ {i t}$ follows a random walk with possible drift. Since $u _ {i}$ is constant for a given individual it should be treated as an individual-specific intercept. The idiosyncratic error $\varepsilon _ {i t}$ plays the role of the error in a standard time series autoregression.

**Referenced equations:**

$$
    𝔼\left[X _ {i s} \varepsilon _ {i t}\right]=0 \qquad (17.17)
$$

**Note (addendum).** Mathematical completion: Three foundational clarifications apply to (17.81)–(17.82): (1) *Covariance-stationarity root condition*: For general autoregressive order $p \ge 1$ in (17.81) (with $X _ {it} \equiv 𝟎$), stability and causal invertibility require all roots $z \in ℂ$ of the reverse characteristic polynomial $\alpha(z) := 1 - \alpha _ {1}z - \dots - \alpha _ {p}z^{p} = 0$ to lie strictly outside the closed unit disk ($\vert z\vert \gt 1$; `Theorem 14.23`), reducing to ${\vert\alpha\vert \lt 1}$ for $p = 1$ in (17.82) (when $\alpha = 1$ in (17.82), $Y _ {it} = Y _ {i0} + u _ {i}t + \sum _ {s=1}^{t}\varepsilon _ {is}$ is a random walk with **individual-specific drift $u _ {i}$**, so $u _ {i} = 0$ is needed if driftless). (2) *Conditional vs unconditional first-order autocorrelation in (17.82)*: When ${\vert\alpha\vert \lt 1}$ and $Y _ {i t}$ is initialized from its conditional stationary law ((17.83)), $\alpha = \mathop{\mathrm{corr}}\nolimits(Y _ {it}, Y _ {i,t-1} \mid u _ {i})$ is the *within-individual* (conditional on $u _ {i}$) first-order autocorrelation, whereas the *unconditional* cross-sectional correlation is $\mathop{\mathrm{corr}}\nolimits(Y _ {it}, Y _ {i,t-1}) = \frac{\sigma _ {u}^{2}/(1 - \alpha)^{2} + \alpha\sigma _ {\varepsilon}^{2}/(1 - \alpha^{2})}{\sigma _ {u}^{2}/(1 - \alpha)^{2} + \sigma _ {\varepsilon}^{2}/(1 - \alpha^{2})} = w + (1 - w)\alpha \ge \alpha$ where $w := \frac{\sigma _ {u}^{2}/(1 - \alpha)^{2}}{\sigma _ {u}^{2}/(1 - \alpha)^{2} + \sigma _ {\varepsilon}^{2}/(1 - \alpha^{2})} \in [0, 1)$—which is strictly positive when $\alpha = 0$ and $\sigma _ {u}^{2} \gt 0$ ($w \gt 0$, spurious state dependence vs unobserved heterogeneity; Heckman (1981)) and explains why pooled OLS of $Y _ {i t}$ on $Y _ {i,t-1}$ converges to $\alpha + (1 - \alpha)w \gt \alpha$ (upward biased whenever $\sigma _ {u}^{2} \gt 0$, bracketing true $\alpha$ between downward-biased $\widehat{\alpha} _ {\mathrm{fe}}$ and upward-biased $\widehat{\alpha} _ {\mathrm{pool}}$; Bond (2002))! (3) *Failure of strict exogeneity*: Because $Y _ {i,t-1} = \alpha Y _ {i,t-2} + u _ {i} + \varepsilon _ {i,t-1}$ has $𝔼[Y _ {i,t-1}\varepsilon _ {i,t-1}] = \sigma _ {\varepsilon}^{2} \ne 0$, the lagged dependent variable $Y _ {i,t-1}$ is predetermined (`Definition 17.2`) but *never* strictly exogenous (`Definition 17.1`).

**Note.** Section 17.36 Dynamic Panel Models. Source passage: Ch_17/Ch_17.md, lines 1798-1812; manuscript p. 639-640.

**Note (references).** (1) Bond, Stephen R. (2002): “Dynamic panel data models: A guide to micro data methods and practice,” *Portuguese Economic Journal*, 1, 141-162. · [DOI 10.1007/s10258-002-0009-9](https://doi.org/10.1007/s10258-002-0009-9) (2) Heckman, James J. (1981): “Heterogeneity and state dependence,” in Sherwin Rosen (editor) *Studies in Labor Markets*, University of Chicago Press. · [Containing volume DOI 10.7208/chicago/9780226726304.001.0001](https://doi.org/10.7208/chicago/9780226726304.001.0001) · [Containing volume ISBN 0-226-72628-2](https://openlibrary.org/isbn/0226726282)
