[Econometrics: records](../README.md) / [`ch16`](README.md)

### Definition (16.5 over-differenced process)

**Depends on:** none

**Statement.**
Take a univariate series $Y _ {t}$. Theorems 16.3 and 16.4 showed that if $\Delta Y _ {t}$ is stationary and mean zero then the level process $Y _ {t}$, suitably scaled, is asymptotically a Brownian motion with variance $\omega^{2}$. For this theory to be meaningful this variance should be strictly positive definite. To see why this is a potential restriction suppose that $Y _ {t}=a(\mathrm{\nobreakspace L}) e _ {t}$ where the coefficients of $a(z)$ are absolutely convergent and $e _ {t}$ is i.i.d. $\left(0, \sigma^{2}\right)$. Then $\Delta Y _ {t}=b(\mathrm{\nobreakspace L}) e _ {t}$ where $b(z)=(1-z) a(z)$ so $\omega^{2}=b(1)^{2} \sigma^{2}=0$. That is, $\Delta Y _ {t}$ has a long-run variance of 0 . We call the process $\Delta Y _ {t}$ **over-differenced**, since $Y _ {t}$ is strictly stationary and does not require differencing to achieve stationarity.

**Note (addendum).** Mathematical completion: In spectral terms (Chapter 14), if $Y _ {t} = a(\mathrm{L})e _ {t}$ with $\sum _ {j=0}^{\infty}\vert a _ {j}\vert \lt \infty$ and white noise $e _ {t} \sim (0, \sigma^{2})$, then $\Delta Y _ {t} = (1 - \mathrm{L})a(\mathrm{L})e _ {t} = b(\mathrm{L})e _ {t}$ satisfies $\sum _ {j=0}^{\infty}\vert b _ {j}\vert \le 2\sum _ {j=0}^{\infty}\vert a _ {j}\vert \lt \infty$ and has spectral density $f _ {\Delta Y}(\lambda) = \frac{\sigma^{2}}{2\pi}\vert1 - e^{-i\lambda}\vert^{2}\vert a(e^{-i\lambda})\vert^{2} = \frac{2\sigma^{2}}{\pi}\sin^{2}(\lambda/2)\vert a(e^{-i\lambda})\vert^{2}$, which vanishes at frequency zero: $\omega^{2} = 2\pi f _ {\Delta Y}(0) = b(1)^{2}\sigma^{2} = 0$. Consequently, the standardized partial sum $n^{-1/2}\sum _ {t=1}^{\lfloor nr \rfloor}\Delta Y _ {t} = n^{-1/2}(Y _ {\lfloor nr \rfloor} - Y _ {0}) \xrightarrow{p} 0$ uniformly on $[0, 1]$ (`Theorem 6.15`), degenerating to the zero process rather than a non-trivial Brownian motion.

**Note.** Defines an over-differenced process $\Delta Y _ t$ as the first difference of an already stationary process $Y _ t = a(\mathrm{L}) e _ t$, which consequently has zero long-run variance ($\omega^2 = 0$). Section 16.5 Orders of Integration. Source passage: Ch_16/Ch_16.md, lines 224-224; manuscript p. 554.
