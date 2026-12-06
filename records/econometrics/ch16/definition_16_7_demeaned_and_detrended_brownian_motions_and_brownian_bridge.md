[Econometrics: records](../README.md) / [`ch16`](README.md)

### Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge)

**Depends on:** Definition 16.1

**Statement.**
Take demeaning. The demeaned version of $Y _ {t}$ is $Y _ {t}^{\ast}=Y _ {t}-\bar{Y} _ {n}$. An important observation is that $Y _ {t}^{\ast}$ is invariant to the initial condition $Y _ {0}$, so without loss of generality we simply assume $Y _ {0}=0$.

The normalized process is

$$
    Z _ {n}^{\ast}(r)=\frac{1}{\sqrt{n}} Y _ {\lfloor n r\rfloor}-\frac{1}{\sqrt{n}} \bar{Y} _ {n}=Z _ {n}(r)-Z _ {n}(1) \underset{d}{\rightarrow} B(r)-\int _ {0}^{1} B \stackrel{\text { def }}{=} B^{\ast}(r) .
$$

$B^{\ast}(r)$ is **demeaned Brownian motion**. It has the property that $\int _ {0}^{1} B^{\ast}(r) d r=0$.

Take linear detrending. Based on least squares estimation of a linear trend the detrended series is $Y _ {t}^{\ast \ast}=Y _ {t}-X _ {t}^{\prime} \widehat{\beta}$ where $X _ {t}=(1, t)^{\prime}$. Like the demeaned series the detrended series is invariant to $Y _ {0}$. The associated normalized process is

$$
    \begin{aligned}
    Z _ {n}^{\ast \ast}(r) & =\frac{1}{\sqrt{n}} Y _ {\lfloor n r\rfloor}-\frac{1}{\sqrt{n}} X _ {\lfloor n r\rfloor}^{\prime} \widehat{\beta} \cr
    & =Z _ {n}(r)-X(\lfloor n r\rfloor / n)^{\prime} D _ {n} \frac{1}{\sqrt{n}} \widehat{\beta} \cr
    & \xrightarrow[d]{ } B(r)-X(r)^{\prime}\left(\int _ {0}^{1} X X^{\prime}\right)^{-1}\left(\int _ {0}^{1} X B\right) \stackrel{\text { def }}{=} B^{\ast \ast}(r) .
    \end{aligned}
$$

$B^{\ast \ast}(r)$ is the continuous-time residual of the Brownian motion $B(r)$ projected orthogonal to $X(r)=$ $(1, r)^{\prime}$. We call $B^{\ast \ast}(r)$ **detrended Brownian motion**.

There is another method of detrending through first differencing. Suppose that $Y _ {t}=\beta _ {0}+\beta _ {1} t+Z _ {t}$. The first difference is $\Delta Y _ {t}=\beta _ {1}+\Delta Z _ {t}$. An estimator of $\beta _ {1}$ is the sample mean of $\Delta Y _ {t}$ :

$$
    \overline{\Delta Y} _ {n}=\frac{1}{n} \sum _ {t=1}^{n} \Delta Y _ {t}=\frac{Y _ {n}-Y _ {0}}{n} .
$$

The normalization $Z _ {0}=0$ implies $Y _ {0}=\beta _ {0}$ so an estimator of $\beta _ {0}$ is $Y _ {0}$. The detrended version of $Y _ {t}$ is $\widetilde{Y} _ {t}=Y _ {t}-Y _ {0}-(t / n)\left(Y _ {n}-Y _ {0}\right)$. The associated normalized process is

$$
    \widetilde{Z} _ {n}(r)=Z _ {n}(r)-\frac{\lfloor n r\rfloor}{n} Z _ {n}(1) \underset{d}{\longrightarrow} B(r)-r B(1) \stackrel{\text { def }}{=} V(r) .
$$

$V(r)$ is called a **Brownian Bridge** or a **tied-down Brownian motion**. It has the property that $V(0)=V(1)=$ 0 . It is also a detrended version of $B(r)$ but is distinct from the linearly detrended version $B^{\ast}(r)$.

**Note (printed slip).** In the demeaning display, the intermediate expression prints $Z _ n^\ast(r) = \frac{1}{\sqrt{n}} Y _ {\lfloor nr \rfloor} - \frac{1}{\sqrt{n}} \bar{Y} _ n = Z _ n(r) - Z _ n(1)$; since $n^{-1/2}\bar{Y} _ n = \int _ 0^1 Z _ n(s) ds$ rather than $Z _ n(1)$, read $Z _ n(r) - \int _ 0^1 Z _ n(s) ds$.

**Note (printed slip).** The sentence contrasting the Brownian bridge $V(r)$ with linearly detrended Brownian motion prints 'linearly detrended version $B^\ast(r)$'; read $B^{\ast\ast}(r)$, since $B^\ast(r)$ denotes demeaned Brownian motion.

**Note (addendum).** Mathematical completion: Viewing $L^{2}([0, 1]; ℝ^{m})$ componentwise as a Hilbert space with inner product $\langle f, g \rangle = \int _ {0}^{1}f(r)g(r)\thinspace dr$, $B^{\ast}(r) = B(r) - \int _ {0}^{1}B(s)\thinspace ds$ is the orthogonal projection residual onto $\lbrace1\rbrace^{\perp}$, while $B^{\ast\ast}(r) = B(r) - X(r)^{\prime}\bigl(\int _ {0}^{1}XX^{\prime}\bigr)^{-1}\int _ {0}^{1}XB = B(r) - (4 - 6r)\int _ {0}^{1}B(s)\thinspace ds - (-6 + 12r)\int _ {0}^{1}sB(s)\thinspace ds$ is the orthogonal projection residual onto $\mathop{\mathrm{span}}\nolimits\lbrace1, r\rbrace^{\perp}$ ($\int _ {0}^{1}B^{\ast\ast}(r)\thinspace dr = \int _ {0}^{1}rB^{\ast\ast}(r)\thinspace dr = 0$). Writing $B(r) = \int _ {0}^{1}\mathbb{1}\lbrace u \le r\rbrace\thinspace dB(u)$ yields the Wiener-integral representation $B^{\ast\ast}(r) = \int _ {0}^{1}G^{\ast\ast}(r, u)\thinspace dB(u)$ with $G^{\ast\ast}(r, u) = \mathbb{1}\lbrace u \le r\rbrace - (1 - u)(1 - 3u + 6ru)$, so all three processes are mean-zero continuous Gaussian processes with marginal variances $\mathop{\mathrm{var}}\nolimits(B^{\ast}(r)) = \bigl(\frac{1}{3} - r(1 - r)\bigr)\Omega$, $\mathop{\mathrm{var}}\nolimits(V(r)) = r(1 - r)\Omega$, and $\mathop{\mathrm{var}}\nolimits(B^{\ast\ast}(r)) = \bigl(\frac{2}{15} - \frac{6}{5}r(1 - r) + 4r^{2}(1 - r)^{2}\bigr)\Omega$ (confirming free endpoints $\mathop{\mathrm{var}}\nolimits(B^{\ast\ast}(0)) = \mathop{\mathrm{var}}\nolimits(B^{\ast\ast}(1)) = \frac{2}{15}\Omega$ vs pinned endpoints $\mathop{\mathrm{var}}\nolimits(V(0)) = \mathop{\mathrm{var}}\nolimits(V(1)) = 0$, and integrated expected squared norms $\frac{1}{6}\mathop{\mathrm{tr}}\nolimits(\Omega)$ for $B^{\ast}$ and $V$ vs $\frac{1}{15}\mathop{\mathrm{tr}}\nolimits(\Omega)$ for $B^{\ast\ast}$). Furthermore, if the true data-generating process contains a deterministic intercept and linear trend $Y _ {t} = \gamma _ {0} + \gamma _ {1}t + Y _ {t}^{0}$ with $Y _ {t}^{0} \sim I(1)$, $Y _ {t}^{\ast}$ is invariant to $\gamma _ {0}$ (eliminating any initial condition $Y _ {0}$), whereas both $Y _ {t}^{\ast\ast}$ and $\widetilde{Y} _ {t}$ are algebraically invariant to $(\gamma _ {0}, \gamma _ {1})$ because $(1, t)^{\prime}$ lies in the column space of the OLS trend regressors and $\widetilde{Y} _ {t} = Y _ {t}^{0} - Y _ {0}^{0} - (t/n)(Y _ {n}^{0} - Y _ {0}^{0})$ cancels $\gamma _ {0} + \gamma _ {1}t$ identically.

**Note.** Defines the demeaned series $Y _ t^\ast = Y _ t - \bar{Y} _ n$ and demeaned Brownian motion $B^\ast(r) = B(r) - \int _ 0^1 B$, the OLS linearly detrended series $Y _ t^{\ast\ast} = Y _ t - X _ t'\widehat{\beta}$ and detrended Brownian motion $B^{\ast\ast}(r) = B(r) - X(r)'(\int _ 0^1 XX')^{-1}(\int _ 0^1 XB)$, and the first-difference detrended series $\widetilde{Y} _ t = Y _ t - Y _ 0 - (t/n)(Y _ n - Y _ 0)$ and Brownian bridge (tied-down Brownian motion) $V(r) = B(r) - r B(1)$, together with their normalized sample processes $Z _ n^\ast(r)$, $Z _ n^{\ast\ast}(r)$, and $\widetilde{Z} _ n(r)$. Section 16.7 Demeaning and Detrending. Source passage: Ch_16/Ch_16.md, lines 333-367; manuscript p. 557-558.
