[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.26 impulse response function)

**Depends on:** Definition 14.7, Definition (14.21 infinite-order moving average process)

**Statement.**
The coefficients of the moving average representation

$$
    \begin{aligned}
    Y _ {t} & =b(\mathrm{\nobreakspace L}) e _ {t} \cr
    & =\sum _ {j=0}^{\infty} b _ {j} e _ {t-j} \cr
    & =b _ {0} e _ {t}+b _ {1} e _ {t-1}+b _ {2} e _ {t-2}+\cdots
    \end{aligned}
$$

are known among economists as the **impulse response function (IRF)**. Often the IRF is scaled by the standard deviation of $e _ {t}$. We discuss this scaling at the end of the section. In linear models the impulse response function is defined as the change in $Y _ {t+j}$ due to a shock at time $t$. This is

$$
    \frac{\partial}{\partial e _ {t}} Y _ {t+j}=b _ {j} .
$$

This means that the coefficient $b _ {j}$ can be interpreted as the magnitude of the impact of a time $t$ shock on the time $t+j$ variable. Plots of $b _ {j}$ can be used to assess the time-propagation of shocks.

As mentioned at the beginning of the section it is often desirable to scale the IRF so that it is the response to a one-deviation shock. Let $\sigma^{2}=\mathop{\mathrm{var}}\nolimits\left[e _ {t}\right]$ and define $\varepsilon _ {t}=e _ {t} / \sigma$ which has unit variance. Then the IRF at $\mathop{\mathrm{lag}}\nolimits j$ is

$$
    \mathrm{IRF} _ {j}=\frac{\partial}{\partial \varepsilon _ {t}} Y _ {t+j}=\sigma b _ {j} .
$$

**Note (addendum).** Mathematical completion: Under causal stationarity (`Theorem 14.24`) with $\sum _ {j=0}^\infty \vert b _ j\vert \lt \infty$ ($b _ j = e _ 1'𝑨^j e _ 1$, $b _ 0 = 1$), writing $Y _ {t+j} = \mu + \sum _ {k=0}^\infty b _ k e _ {t+j-k}$ gives three rigorous interpretations of $\mathop{\mathrm{IRF}}\nolimits(j) = \frac{\partial}{\partial e _ t}Y _ {t+j} = b _ j$: (i) *Pathwise partial derivative*: holding $(e _ s) _ {s \ne t}$ fixed on the full-measure absolute-convergence set $\Omega^\ast$ (`Theorem 14.24`), $Y _ {t+j}$ is an affine function of $e _ t$ with exact derivative $b _ j$; (ii) *Linear projection update*: under $e _ t \sim \mathrm{WN}(0, \sigma^2)$ with $\sigma^2 \gt 0$, $𝒫 _ t[Y _ {t+j}] - 𝒫 _ {t-1}[Y _ {t+j}] = b _ j e _ t$ in $L^2$ (`Result (15.5 impulse response equals Wold coefficient)`); (iii) *Conditional expectation response*: if $(e _ t, ℱ _ t)$ is an MDS (`Definition 14.4`), $𝔼[Y _ {t+j} \mid ℱ _ t] - 𝔼[Y _ {t+j} \mid ℱ _ {t-1}] = b _ j e _ t$ $ℙ$-a.s. Moreover, the cumulative long-run multiplier exists and equals $\sum _ {j=0}^\infty b _ j = \alpha(1)^{-1} = \frac{1}{1 - \alpha _ 1 - \cdots - \alpha _ p}$.

**Note.** Section 14.26 Impulse Response Function. Source passage: Ch_14/Ch_14.md, lines 1141-1157, 1201-1205; manuscript p. 475-476.
