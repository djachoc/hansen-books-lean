[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.5 cumulative and long-run impulse response)

**Depends on:** Definition (15.4 multivariate Wold lag polynomial), Definition (15.5 impulse response function)

**Statement.**
Closely related to the IRF is the **cumulative impulse response function (CIRF)** defined as

$$
    \mathop{\mathrm{CIRF}}\nolimits(h)=\sum _ {\ell=1}^{h} \frac{\partial}{\partial e _ {t}^{\prime}} 𝒫 _ {t}\left[Y _ {t+\ell}\right]=\sum _ {\ell=1}^{h} \Theta _ {\ell} .
$$

The cumulative impulse response is the accumulated (summed) responses on $Y _ {t}$ from time $t$ to $t+h$. The limit of the cumulative impulse response as $h \rightarrow \infty$ is the **long-run impulse response matrix**

$$
    𝑪=\lim _ {h \rightarrow \infty} \mathop{\mathrm{CIRF}}\nolimits(h)=\sum _ {\ell=1}^{\infty} \Theta _ {\ell}=\Theta(1)=𝑨(1)^{-1} .
$$

This is the full (summed) effect of the innovation over all time.

It is useful to observe that when a VAR is estimated on differenced observations $\Delta Y _ {t}$ then cumulative impulse response is

$$
    \mathop{\mathrm{CIRF}}\nolimits(h)=\frac{\partial}{\partial e _ {t}^{\prime}} 𝒫 _ {t}\left[\sum _ {\ell=1}^{h} \Delta Y _ {t+\ell}\right]=\frac{\partial}{\partial e _ {t}^{\prime}} 𝒫 _ {t}\left[Y _ {t+h}\right]
$$

which is the impulse response for the variable $Y _ {t}$ in levels. More generally, when a VAR is estimated with some variables in levels and some in differences then the cumulative impulse response for the second group will coincide with the impulse responses for the same variables measured in levels.

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell} \qquad (15.3)
$$

$$
    𝑨(z)=𝑰 _ {m}-\sum _ {\ell=1}^{\infty} 𝑨 _ {\ell} z^{\ell} \qquad (15.4)
$$

**Note (printed slip).** The display for the long-run impulse response matrix prints $𝑪 = \sum _ {\ell=1}^{\infty} \Theta _ {\ell} = \Theta(1) = 𝑨(1)^{-1}$, omitting the $\ell = 0$ impact term $\Theta _ 0 = 𝑰 _ m$ from $\Theta(1) = \sum _ {\ell=0}^{\infty} \Theta _ {\ell}$ (summing $\mathop{\mathrm{CIRF}}\nolimits(h)$ from $\ell = 0$ rather than $\ell = 1$ reconciles the limit with $\Theta(1)$ and with the level response of differenced variables $Y _ {t+h} - Y _ {t-1} = \sum _ {\ell=0}^{h} \Delta Y _ {t+\ell}$).

**Note (addendum).** Mathematical completion: Existence of the finite long-run impulse response matrix $\Theta(1) = \sum _ {\ell=0}^{\infty} \Theta _ {\ell}$ (including the $\ell = 0$ impact matrix $\Theta _ 0 = 𝑰 _ m$, per the printed-slip note) requires convergence of the series $\sum _ {\ell=0}^{\infty} \Theta _ {\ell}$ in $ℝ^{m \times m}$, which is guaranteed under absolute summability $\sum _ {\ell=0}^{\infty} \Vert\Theta _ {\ell}\Vert \lt \infty$ (`Theorem 15.3` with weighted summability, or `Theorem 15.7` for any causal stationary $\mathop{\mathrm{VAR}}\nolimits(p){}$). Moreover, the identity $\Theta(1) = 𝑨(1)^{-1}$ additionally requires $𝑨(1) = 𝑰 _ m - \sum _ {\ell=1}^{\infty} 𝑨 _ {\ell}$ to be invertible ($\det 𝑨(1) \ne 0$): for a stationary $\mathop{\mathrm{VAR}}\nolimits(p)$ (`Theorem 15.7`), all roots of $\det 𝑨(z) = 0$ satisfy $\vert r\vert \gt 1$ so $z = 1$ is not a root and $\det 𝑨(1) \ne 0$, whereas if $\Delta Y _ t$ is over-differenced (e.g., $Y _ t$ is already $I(0)$ so $\Delta Y _ t = (1 - \mathrm{L})Y _ t$ has $\Theta _ {\Delta}(1) = 𝟎$) then $\Theta _ {\Delta}(1)$ is singular and no convergent $𝑨(1)^{-1}$ exists (Kilian and Lütkepohl (2017, Section 10.1)). Finally, for differenced observations $\Delta Y _ s = Y _ s - Y _ {s-1}$, exact telescoping from period $t - 1$ to $t + h$ is $Y _ {t+h} = Y _ {t-1} + \sum _ {\ell=0}^h \Delta Y _ {t+\ell}$; since $Y _ {t-1} \in ℳ _ {t-1}$ has zero derivative with respect to $e _ t$, $\frac{\partial}{\partial e _ t^{\prime}}𝒫 _ t[Y _ {t+h}] = \sum _ {\ell=0}^h \frac{\partial}{\partial e _ t^{\prime}}𝒫 _ t[\Delta Y _ {t+\ell}] = \sum _ {\ell=0}^h \Theta _ {\Delta,\ell}$ (starting at $\ell = 0$, not $\ell = 1$).

**Note.** Section 15.5 Impulse Response. Source passage: Ch_15/Ch_15.md, lines 198-218; manuscript p. 516.

**Note (references).** (1) Kilian, Lutz and Helmut Lütkepohl: (2017): *Structural Vector Autoregressive Analysis*, Cambridge University Press. · [DOI 10.1017/9781108164818](https://doi.org/10.1017/9781108164818)
