[Econometrics: records](../README.md) / [`ch19`](README.md)

### Theorem 19.8

**Depends on:** Assumption 19.1, Definition 19.1, Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Theorem 19.2, Definition (19.16 variance estimators and standard errors for kernel regression), hansen_2022_probabilitystatistics :: Theorem 17.6

**Regime.** i.i.d. sample; bounded second-order kernel K; inherited: Assumption 19.1, Definition 19.1

**Delivers.** pointwise consistency in probability of m_nw(x) and m_LL(x) for m(x)

**Statement.**
**Theorem 19.8** Under Assumption 19.1, $\widehat{m} _ {\mathrm{nw}}(x) \underset{p}{\longrightarrow} m(x)$ and $\widehat{m} _ {\mathrm{LL}}(x) \underset{p}{\longrightarrow} m(x)$.

**Referenced equations:**

$$
    \widehat{f}(x)=\frac{1}{n b} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{b}\right) \qquad (19.19)
$$

$$
    \widehat{b}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)\left(m\left(x _ {i}\right)-m(x)\right) . \qquad (19.28)
$$

$$
    \begin{aligned}
    𝔼[\widehat{b}(x)] & =\frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)(m(X)-m(x))\right] \cr
    & =\int _ {-\infty}^{\infty} \frac{1}{h} K\left(\frac{v-x}{h}\right)(m(v)-m(x)) f(v) d v \cr
    & =\int _ {-\infty}^{\infty} K(u)(m(x+h u)-m(x)) f(x+h u) d u .
    \end{aligned} \qquad (19.29)
$$

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[\widehat{b}(x)] & =\frac{1}{n h^{2}} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right)(m(X)-m(x))\right] \cr
    & \leq \frac{1}{n h^{2}} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2}(m(X)-m(x))^{2}\right] \cr
    & =\frac{1}{n h} \int _ {-\infty}^{\infty} K(u)^{2}(m(x+h u)-m(x))^{2} f(x+h u) d u \cr
    & =\frac{1}{n h} \int _ {-\infty}^{\infty} u^{2} K(u)^{2} d u\left(m^{\prime}(x)\right)^{2} f(x)\left(h^{2}+o(1)\right) \cr
    & \leq \frac{h}{n} \bar{K}\left(m^{\prime}(x)\right)^{2} f(x)+o\left(\frac{h}{n}\right) .
    \end{aligned} \qquad (19.33)
$$

**Proof.**
We can write the Nadaraya-Watson estimator as

$$
    \widehat{m} _ {\mathrm{nw}}(x)=m(x)+\frac{\widehat{b}(x)}{\widehat{f}(x)}+\frac{\widehat{g}(x)}{\widehat{f}(x)} \qquad (19.36)
$$

where $\widehat{f}(x)$ is the estimator (19.19), $\widehat{b}(x)$ is defined in (19.28), and

$$
    \widehat{g}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) e _ {i} . \qquad (19.37)
$$

Since $\widehat{f}(x) \underset{p}{\longrightarrow} f(x)\gt0$ by Theorem 17.6 of *Probability and Statistics for Economists*, the proof is completed by showing $\widehat{b}(x) \underset{p}{\longrightarrow} 0$ and $\widehat{g}(x) \underset{p}{\longrightarrow} 0$.

Take $\widehat{b}(x)$. From (19.29) and the continuity of $m(x)$ and $f(x)$

$$
    𝔼[\widehat{b}(x)]=\int _ {-\infty}^{\infty} K(u)(m(x+h u)-m(x)) f(x+h u) d u=o(1)
$$

as $h \rightarrow \infty$. From (19.33),

$$
    n h \mathop{\mathrm{var}}\nolimits[\widehat{b}(x)] \leq \int _ {-\infty}^{\infty} K(u)^{2}(m(x+h u)-m(x))^{2} f(x+h u) d u=o(1)
$$

as $h \rightarrow \infty$. Thus $\mathop{\mathrm{var}}\nolimits[\widehat{b}(x)] \longrightarrow 0$. By Markov's inequality we conclude $\widehat{b}(x) \xrightarrow{p} 0$.

Take $\widehat{g}(x)$. Since $\widehat{g}(x)$ is linear in $e _ {i}$ and $𝔼[e \mid X]=0$, we find $𝔼[\widehat{g}(x)]=0$. Since $\widehat{g}(x)$ is an average of independent random variables, the variance is smaller than the second moment, and the definition $\sigma^{2}(X)=𝔼\left[e^{2} \mid X\right]$

$$
    \begin{aligned}
    n h \mathop{\mathrm{var}}\nolimits[\widehat{g}(x)] & =\frac{1}{h} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right) e\right] \cr
    & \leq \frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2} e^{2}\right] \cr
    & =\frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2} \sigma^{2}(X)\right] \cr
    & =\int _ {-\infty}^{\infty} K(u)^{2} \sigma^{2}(x+h u) f(x+h u) d u \cr
    & =R _ {K} \sigma^{2}(x) f(x)+o(1)
    \end{aligned} \qquad (19.38)
$$

because $\sigma^{2}(x)$ and $f(x)$ are continuous in $x$. Thus $\mathop{\mathrm{var}}\nolimits[\widehat{g}(x)] \longrightarrow 0$. By Markov's inequality we conclude $\widehat{g}(x) \underset{p}{\longrightarrow} 0$, completing the proof.

**Note (printed slip).** In the proof, the passages bounding $𝔼[\widehat{b}(x)]$ and $nh\mathop{\mathrm{var}}\nolimits[\widehat{b}(x)]$ both print 'as $h \rightarrow \infty$'; read 'as $h \rightarrow 0$'.

**Note (addendum).** Mathematical completion (unbounded-kernel tail hypothesis and omitted proof for $\widehat{m} _ {\mathrm{LL}}(x){}$): Under bounded kernel support $K(u) = 0$ for $\vert u\vert \gt a$ (Section 19.26), `Assumption 19.1` alone suffices with no global moment condition on $Y$, because for $h \le \delta/a$ only observations in $[x - \delta, x + \delta] \subset 𝒩$ receive nonzero weight, where $m$, $f$, and $\sigma^{2}$ are continuous and hence bounded (with $o(1)$ in $𝔼[\widehat{b}(x)]$ and $nh\mathop{\mathrm{var}}\nolimits[\widehat{b}(x)]$ as $h \to 0$, repairing the printed $h \to \infty$). However, if $K$ has unbounded support (such as the Gaussian kernel $K = \phi$), `Assumption 19.1` alone *without* global integrability $𝔼\vert Y\vert \lt \infty$ is false: take $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $e _ {i} \equiv 0$, $x = 0$, $h = n^{-1/5}$, $K = \phi$, and $m \in C^{\infty}(ℝ)$ vanishing on $[-1, 1]$ ($m(0) = 0$) with $m(v) = \exp(e^{v^{2}})$ for $\vert v\vert \ge 2$; on $\lbrace\sqrt{\log n} \le \max _ {1 \le i \le n}\vert X _ {i}\vert \le 2\sqrt{\log n}\rbrace$ (an event of probability ${1} - o(1){}$), the extreme observation contributes $\ge (2\pi)^{-1/2}n^{-4/5}\exp(n - 2(\log n)n^{2/5}) \to +\infty$ to the numerator while $\widehat{f}(0) \xrightarrow{p} (2\pi)^{-1/2}$, so $\widehat{m} _ {\mathrm{nw}}(0) \xrightarrow{p} +\infty \ne 0$. Conversely, once $𝔼\vert Y\vert \lt \infty$ (`Integrable Y`, already implicit in $m(X) = 𝔼[Y \mid X]$) and $\lim _ {\vert u\vert\to\infty}\vert u\vert^{r+1}K(u) = 0$ ($r = 0$ for NW; $r = 0, 1, 2$ for LL, which holds for $K = \phi$), fixing ${\delta \gt 0}$ with $[x - \delta, x + \delta] \subset 𝒩$ bounds every outer tail sum by $\bigl\vert(nh)^{-1}\sum _ {\vert X _ {i}-x\vert \gt \delta} U _ {i}^{r}K(U _ {i})Y _ {i}\bigr\vert \le \delta^{-(r+1)}(\sup _ {\vert u\vert \gt \delta/h}\vert u\vert^{r+1}K(u))\bigl(n^{-1}\sum _ {i=1}^{n}\vert Y _ {i}\vert\bigr) = o(1)O _ {p}(1) = o _ {p}(1)$ via `Theorem 6.1`, reducing unbounded kernels directly to the $[x - \delta, x + \delta]$ case! *Omitted derivative-free proof of* $\widehat{m} _ {\mathrm{LL}}(x) \xrightarrow{p} m(x)$: Set $𝑨 _ {h} = \mathop{\mathrm{diag}}\nolimits(1, h)$ and $U _ {i} = (X _ {i} - x)/h$. As proved in `Theorem 19.2`, under `Assumption 19.1` and `Definition 19.1` alone, $𝑺 _ {n} = (nh)^{-1}𝑨 _ {h}^{-1}𝒁^{\prime}𝑲𝒁𝑨 _ {h}^{-1} \xrightarrow{p} f(x)\mathop{\mathrm{diag}}\nolimits(1, \kappa _ {2}(K)) \gt 0$ ($\kappa _ {2}(K) = \int u^{2}K(u)\thinspace du \gt 0$), so $ℙ(\det 𝑺 _ {n} \gt 0) \to 1$. On $\lbrace\det 𝑺 _ {n} \gt 0\rbrace$, since $(𝒁^{\prime}𝑲𝒁)^{-1}𝒁^{\prime}𝑲𝒁(m(x)e _ {1}) = m(x)e _ {1}$, we have $\widehat{m} _ {\mathrm{LL}}(x) - m(x) = e _ {1}^{\prime}𝑺 _ {n}^{-1}(\widehat{𝒃} _ {\mathrm{LL}}(x) + \widehat{𝒈} _ {\mathrm{LL}}(x))$ where $\widehat{b} _ {\mathrm{LL},j}(x) := (nh)^{-1}\sum _ {i=1}^{n} U _ {i}^{j}K(U _ {i})(m(X _ {i}) - m(x))$ and $\widehat{g} _ {\mathrm{LL},j}(x) := (nh)^{-1}\sum _ {i=1}^{n} U _ {i}^{j}K(U _ {i})e _ {i}$ ($j = 0, 1$). Truncating to $\vert X _ {i} - x\vert \le \delta$ if needed, continuity of $m$ and $f$ at $x$ gives $\vert 𝔼[\widehat{b} _ {\mathrm{LL},j}(x)]\vert \le \int \vert u\vert^{j}K(u)\vert m(x + hu) - m(x)\vert f(x + hu)\thinspace du \to 0$ and $nh\mathop{\mathrm{var}}\nolimits[\widehat{b} _ {\mathrm{LL},j}(x)] \le \int u^{2j}K(u)^{2}(m(x + hu) - m(x))^{2}f(x + hu)\thinspace du \to 0$, while $𝔼[\widehat{g} _ {\mathrm{LL},j}(x)] = 0$ and $nh\mathop{\mathrm{var}}\nolimits[\widehat{g} _ {\mathrm{LL},j}(x)] \le \int u^{2j}K(u)^{2}\sigma^{2}(x + hu)f(x + hu)\thinspace du = O(1)$, whence $\mathop{\mathrm{var}}\nolimits[\widehat{g} _ {\mathrm{LL},j}(x)] = O((nh)^{-1}) \to 0$. Markov's inequality yields $\widehat{𝒃} _ {\mathrm{LL}}(x) \xrightarrow{p} 𝟎$ and $\widehat{𝒈} _ {\mathrm{LL}}(x) \xrightarrow{p} 𝟎$, and `Theorem 6.6` gives $\widehat{m} _ {\mathrm{LL}}(x) - m(x) \xrightarrow{p} 0$ with no differentiability beyond continuity of $m$, $f$, and $\sigma^{2}$ near $x$.

**Note.** Section 19.26 proves consistency for the Nadaraya-Watson estimator under the bounded-support kernel assumption stated at the start of Section 19.26. For the local linear estimator, the text after the theorem refers to Fan and Gijbels (1996). Section 19.13 Asymptotic Distribution. Source passage: Ch_19/Ch_19.md, lines 548-548; proof lines 1111-1151; manuscript p. 687.

**Note (references).** (1) Fan, Jianqing and Irene Gijbels (1996): *Local Polynomial Modelling and Its Applications*, Chapman-Hall. · [Digital reprint DOI 10.1201/9780203748725](https://doi.org/10.1201/9780203748725) · [Print ISBN 0-412-98321-4](https://openlibrary.org/isbn/0412983214) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/InteriorLimits.lean#L95-L163)
