[Econometrics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.7 detrended random walk)

**Depends on:** Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge), Theorem 16.5, Example (16.6 simulated random walk means and fitted trend)

**Statement.**
To illustrate, Figure 16.2 displays two detrended versions of the series from Figure 16.1. Panel (a) shows the linear detrended series $Y _ {t}^{\ast}$. Panel (b) shows the first-difference detrended series $\widetilde{Y} _ {t}$. They are visually similar to one another and to Figure 16.1 except that the strong linear trend has been removed.

*[Figure 16.2: image not reproduced; see manuscript p. 559.]*

Figure 16.2: Detrended Random Walk

**Note (printed slip).** The description of Figure 16.2(a) prints 'linear detrended series $Y _ t^\ast$'; read $Y _ t^{\ast\ast}$, since $Y _ t^\ast$ denotes the demeaned series.

**Note (addendum).** Mathematical completion: Both detrended processes remain non-stationary $O _ {p}(n^{1/2})$ processes—neither detrending method converts a unit-root process into an $I(0)$ series! By `Theorem 16.5` and `Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge)`, for unit-variance innovations ($n^{-1/2}Y _ {\lfloor nr \rfloor}^{\ast\ast} \xrightarrow{d} W^{\ast\ast}(r)$ and $n^{-1/2}\widetilde{Y} _ {\lfloor nr \rfloor} \xrightarrow{d} V(r){}$), the two limits differ at the sample boundaries and in integrated variance: $V(0) = V(1) = 0$ a.s. with $𝔼[\int _ {0}^{1}V(r)^{2}\thinspace dr] = \int _ {0}^{1}r(1 - r)\thinspace dr = \frac{1}{6}$, whereas OLS linear detrending minimizes the sample sum of squared residuals over all affine functions of $t$, achieving strictly smaller expected integrated squared residual $𝔼[\int _ {0}^{1}W^{\ast\ast}(r)^{2}\thinspace dr] = \frac{1}{15} \lt \frac{1}{6}$ while leaving nonzero boundary variances $\mathop{\mathrm{var}}\nolimits(W^{\ast\ast}(0)) = \mathop{\mathrm{var}}\nolimits(W^{\ast\ast}(1)) = \frac{2}{15}$.

**Note.** Compares OLS linear detrending and first-difference detrending visually on the simulated random walk from Figure 16.1. Section 16.7 Demeaning and Detrending. Source passage: Ch_16/Ch_16.md, lines 377-377, 383-385; manuscript p. 558-559.
