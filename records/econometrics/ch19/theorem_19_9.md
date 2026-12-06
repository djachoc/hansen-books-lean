[Econometrics: records](../README.md) / [`ch19`](README.md)

### Theorem 19.9

**Depends on:** Assumption 19.1, Definition 19.1, Definition 19.2, Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Theorem 19.1, Theorem 19.2, Theorem 19.8, hansen_2022_probabilitystatistics :: Theorem 17.6, Theorem 6.4

**Regime.** i.i.d. sample; normalized bounded-support kernel K; m''(x) and f'(x) continuous in neighborhood of x; E[&#124;e&#124;^r &#124; X = x] <= sigma-bar < infinity for some r > 2; n h^5 = O(1); inherited: Assumption 19.1, Definition 19.1, Definition 19.2

**Delivers.** asymptotic normality sqrt(nh)(m-hat(x) - m(x) - h^2 B(x)) ->\_d N(0, R_K sigma^2(x) / f(x)) for Nadaraya-Watson and local linear estimators

**Statement.**
**Theorem 19.9** Suppose Assumption 19.1 holds. Assume in addition that $m^{\prime \prime}(x)$ and $f^{\prime}(x)$ are continuous in $𝒩$, that for some $r\gt2$ and $x \in 𝒩$,

$$
    𝔼\left[\vert e\vert^{r} \mid X=x\right] \leq \bar{\sigma}\lt\infty, \qquad (19.14)
$$

and

$$
    n h^{5}=O(1) . \qquad (19.15)
$$

Then

$$
    \sqrt{n h}\left(\widehat{m} _ {\mathrm{nw}}(x)-m(x)-h^{2} B _ {\mathrm{nw}}(x)\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \frac{R _ {K} \sigma^{2}(x)}{f(x)}\right) . \qquad (19.16)
$$

Similarly,

$$
    \sqrt{n h}\left(\widehat{m} _ {\mathrm{LL}}(x)-m(x)-h^{2} B _ {\mathrm{LL}}(x)\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \frac{R _ {K} \sigma^{2}(x)}{f(x)}\right) .
$$

**Referenced equations:**

$$
    \frac{\widehat{b}(x)}{\widehat{f}(x)}=h^{2} B _ {\mathrm{nw}}(x)+o _ {p}\left(h^{2}\right)+O _ {p}\left(\sqrt{\frac{h}{n}}\right) . \qquad (19.34)
$$

$$
    \widehat{m} _ {\mathrm{nw}}(x)=m(x)+\frac{\widehat{b}(x)}{\widehat{f}(x)}+\frac{\widehat{g}(x)}{\widehat{f}(x)} \qquad (19.36)
$$

$$
    \begin{aligned}
    n h \mathop{\mathrm{var}}\nolimits[\widehat{g}(x)] & =\frac{1}{h} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right) e\right] \cr
    & \leq \frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2} e^{2}\right] \cr
    & =\frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2} \sigma^{2}(X)\right] \cr
    & =\int _ {-\infty}^{\infty} K(u)^{2} \sigma^{2}(x+h u) f(x+h u) d u \cr
    & =R _ {K} \sigma^{2}(x) f(x)+o(1)
    \end{aligned} \qquad (19.38)
$$

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\nu _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[\left\Vert Y _ {n i}\right\Vert^{2} \mathbb{1}\left\lbrace\left\Vert Y _ {n i}\right\Vert^{2} \geq \epsilon \nu _ {n}^{2}\right\rbrace\right]=0 . \qquad (6.2)
$$

**Proof.**
From (19.36), Theorem 17.6 of *Probability and Statistics for Economists*, and (19.34) we have

$$
    \begin{aligned}
    \sqrt{n h}\left(\widehat{m} _ {\mathrm{nw}}(x)-m(x)-h^{2} B _ {\mathrm{nw}}(x)\right) & =\sqrt{n h}\left(\frac{\widehat{g}(x)}{\widehat{f}(x)}\right)+\sqrt{n h}\left(\frac{\widehat{b}(x)}{\widehat{f}(x)}-h^{2} B _ {\mathrm{nw}}(x)\right) \cr
    & =\sqrt{n h}\left(\frac{\widehat{g}(x)}{f(x)}\right)\left(1+o _ {p}(1)\right)+\sqrt{n h}\left(o _ {p}\left(h^{2}\right)+O _ {p}\left(\sqrt{\frac{h}{n}}\right)\right) \cr
    & =\sqrt{n h}\left(\frac{\widehat{g}(x)}{f(x)}\right)\left(1+o _ {p}(1)\right)+\left(o _ {p}\left(\sqrt{n h^{5}}\right)+O _ {p}(h)\right) \cr
    & =\sqrt{n h}\left(\frac{\widehat{g}(x)}{f(x)}\right)+o _ {p}(1)
    \end{aligned}
$$

where the final equality holds because $\sqrt{n h} \widehat{g}(x)=O _ {p}(1)$ by (19.38) and the assumption $n h^{5}=O(1)$. The proof is completed by showing $\sqrt{n h} \widehat{g}(x) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, R _ {K} \sigma^{2}(x) f(x)\right)$.

Define $Y _ {n i}=h^{-1 / 2} K\left(\frac{X _ {i}-x}{h}\right) e _ {i}$ which are independent and mean zero. We can write $\sqrt{n h} \widehat{g}(x)=\sqrt{n} \bar{Y}$ as a standardized sample average. We verify the conditions for the Lindeberg CLT (Theorem 6.4). In the notation of Theorem 6.4, set $\bar{\sigma} _ {n}^{2}=\mathop{\mathrm{var}}\nolimits[\sqrt{n} \bar{Y}] \rightarrow R _ {K} f(x) \sigma^{2}(x)$ as $h \rightarrow 0$. The CLT holds if we can verify the Lindeberg condition.

This is an advanced calculation and will not interest most readers. It is provided for those interested in a complete derivation.

Fix ${\epsilon\gt0}$ and ${\delta\gt0}$. Since $K(u)$ is bounded we can write $K(u) \leq \bar{K}$. Let $n h$ be sufficiently large so that

$$
    \left(\frac{\epsilon n h}{\bar{K}^{2}}\right)^{(r-2) / 2} \geq \frac{\bar{\sigma}}{\delta} .
$$

The conditional moment bound (19.14) implies that for $x \in 𝒩$,

$$
    \begin{aligned}
    𝔼\left[\left.e^{2} \mathbb{1}\left\lbrace e^{2}\gt\frac{\epsilon n h}{\bar{K}^{2}}\right\rbrace \right\rvert\thinspace X=x\right] & =𝔼\left[\left.\frac{\vert e\vert^{r}}{\vert e\vert^{r-2}} \mathbb{1}\left\lbrace e^{2}\gt\frac{\epsilon n h}{\bar{K}^{2}}\right\rbrace \right\rvert\thinspace X=x\right] \cr
    & \leq 𝔼\left[\left.\frac{\vert e\vert^{r}}{\left(\epsilon n h / \bar{K}^{2}\right)^{(r-2) / 2}} \right\rvert\thinspace X=x\right] \cr
    & \leq \delta .
    \end{aligned}
$$

Since $Y _ {n i}^{2} \leq h^{-1} \bar{K}^{2} e _ {i}^{2}$ we find

$$
    \begin{aligned}
    𝔼\left[Y _ {n i}^{2} \mathbb{1}\left\lbrace Y _ {n i}^{2}\gt\epsilon n\right\rbrace\right] & \leq \frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2} e^{2} \mathbb{1}\left\lbrace e^{2}\gt\frac{\epsilon n h}{\bar{K}^{2}}\right\rbrace\right] \cr
    & =\frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2} 𝔼\left(\left.e^{2} \mathbb{1}\left\lbrace e^{2}\gt\frac{\epsilon n h}{\bar{K}^{2}}\right\rbrace \right\rvert\thinspace X\right)\right] \cr
    & =\int _ {-\infty}^{\infty} K(u)^{2} 𝔼\left[e^{2} \mathbb{1}\left\lbrace e^{2}\gt\epsilon n h / \bar{K}^{2}\right\rbrace \mid X=x+h u\right] f(x+h u) d u \cr
    & \leq \delta \int _ {-\infty}^{\infty} K(u)^{2} f(x+h u) d u \cr
    & =\delta R _ {K} f(x)+o(1) \cr
    & =o(1)
    \end{aligned}
$$

because $\delta$ is arbitrary. This is the Lindeberg condition (6.2). The Lindeberg CLT (Theorem 6.4) shows that

$$
    \sqrt{n h} \widehat{g}(x)=\sqrt{n} \bar{Y} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, R _ {K} \sigma^{2}(x) f(x)\right) .
$$

This completes the proof.

**Note (addendum).** Mathematical completion (uniform moment quantifier, Lindeberg/Lyapunov normalization, and omitted proof for $\widehat{m} _ {\mathrm{LL}}(x){}$): Three points make the statement and proof fully rigorous, followed by the omitted local linear derivation: (1) *Uniformity of (19.14) on* $𝒩$: Read "for some $r \gt 2$ and $x \in 𝒩$" as the uniform neighborhood bound $\sup _ {v \in 𝒩}𝔼[\vert e\vert^{r} \mid X = v] \le \bar{\sigma} \lt \infty$ for some $r \gt 2$ (which the proof invokes at $v = x + hu \in 𝒩$); boundedness at the single point $x$ (or even $\sigma^{2}(v) \equiv 1$ everywhere) does not suffice—for $X \sim U[-1, 1]$, $m \equiv 0$, $x = 0$, $h = n^{-1/5}$, compactly supported $K$, and $e \mid X = v$ equal to $\pm \vert v\vert^{-3}$ with probability $\vert v\vert^{6}/2$ each and ${0}$ otherwise ($0 \lt \vert v\vert \lt 1$), $\sigma^{2}(v) \equiv 1$ is $C^{\infty}$, yet $ℙ(e _ {i} = 0 \text{ for all } \vert X _ {i}\vert \le ah) = 1 - O(nh^{7}) \to 1$, so $\sqrt{nh}\widehat{m}(0) \xrightarrow{p} 0 \ne \mathrm{N}(0, R _ {K}/f(0))$ (Li and Racine (2007, Chapter 2)). (2) *Exact Lindeberg/Lyapunov normalization in `Theorem 6.4`*: In `Theorem 6.4`, $\nu _ {n}^{2} = \sum _ {i=1}^{n}\mathop{\mathrm{var}}\nolimits[Y _ {ni}] = n(R _ {K}\sigma^{2}(x)f(x) + o(1))$ requires $\sigma^{2}(x) \gt 0$ so that $\nu _ {n}^{2} \gt 0$ for large $n$; for any ${\epsilon \gt 0}$, setting $\epsilon' := \frac{1}{2}\epsilon R _ {K}\sigma^{2}(x)f(x) \gt 0$ gives $\epsilon\nu _ {n}^{2} \ge \epsilon' n$ eventually, so $\nu _ {n}^{-2}\sum _ {i=1}^{n}𝔼[Y _ {ni}^{2}\mathbb{1}\lbrace Y _ {ni}^{2} \ge \epsilon\nu _ {n}^{2}\rbrace] \le (R _ {K}\sigma^{2}(x)f(x)/2)^{-1}𝔼[Y _ {n1}^{2}\mathbb{1}\lbrace Y _ {n1}^{2} \gt \epsilon' n\rbrace] \to 0$ (alternatively, under (19.14) the Lyapunov ratio satisfies $\nu _ {n}^{-r}\sum _ {i=1}^{n}𝔼\vert Y _ {ni}\vert^{r} = O((nh)^{-(r-2)/2}) \to 0$ directly), and `Theorem 6.4` plus `Theorem 6.7` yield $\sqrt{nh}\widehat{g}(x) = (n^{-1}\nu _ {n}^{2})^{1/2}(\nu _ {n}^{-1}\sum _ {i=1}^{n} Y _ {ni}) \xrightarrow{d} \mathrm{N}(0, R _ {K}\sigma^{2}(x)f(x))$; if $\sigma^{2}(x) = 0$, (19.38) gives $\mathop{\mathrm{var}}\nolimits[\sqrt{nh}\widehat{g}(x)] \to 0$, so $\sqrt{nh}\widehat{g}(x) \xrightarrow{p} 0$, matching the degenerate $\mathrm{N}(0, 0)$ limit. (For unbounded kernels like $K = \phi$, assume $𝔼\vert Y\vert \lt \infty$ and $\lim _ {\vert u\vert\to\infty}\vert u\vert^{4}K(u) = 0$.) (3) *Omitted proof for* $\widehat{m} _ {\mathrm{LL}}(x)$ (Fan and Gijbels (1996); Li and Racine (2007, Theorem 2.7)): Using the notation of `Theorem 19.1` and `Theorem 19.8` on $\lbrace\det 𝑺 _ {n} \gt 0\rbrace$ ($ℙ \to 1$), write $\sqrt{nh}(\widehat{m} _ {\mathrm{LL}}(x) - m(x) - h^{2}B _ {\mathrm{LL}}(x)) = \sqrt{nh}(𝔼[\widehat{m} _ {\mathrm{LL}}(x) \mid 𝑿] - m(x) - h^{2}B _ {\mathrm{LL}}(x)) + \sqrt{nh}\thinspace e _ {1}^{\prime}𝑺 _ {n}^{-1}\widehat{𝒈} _ {\mathrm{LL}}(x)$. By Part 2 of `Theorem 19.1` and $n h^{5} = O(1)$, the first term is $\sqrt{nh}(o _ {p}(h^{2}) + O _ {p}(h^{3/2}/\sqrt{n})) = o _ {p}(\sqrt{nh^{5}}) + O _ {p}(h^{2}) = o _ {p}(1)$. In the second term, $\widehat{𝒈} _ {\mathrm{LL}}(x) = (\widehat{g}(x), \widehat{g} _ {1}(x))^{\prime}$ where $\widehat{g} _ {1}(x) = (nh)^{-1}\sum _ {i=1}^{n} U _ {i}K(U _ {i})e _ {i}$ has mean ${0}$ and $nh\mathop{\mathrm{var}}\nolimits[\widehat{g} _ {1}(x)] = \sigma^{2}(x)f(x)\int u^{2}K(u)^{2}\thinspace du + o(1)$, so $\sqrt{nh}\widehat{g} _ {1}(x) = O _ {p}(1)$; meanwhile $𝑺 _ {n} \xrightarrow{p} f(x)𝑰 _ {2}$ implies $e _ {1}^{\prime}𝑺 _ {n}^{-1} = (f(x)^{-1} + o _ {p}(1),\thinspace o _ {p}(1))$. Hence $\sqrt{nh}\thinspace e _ {1}^{\prime}𝑺 _ {n}^{-1}\widehat{𝒈} _ {\mathrm{LL}}(x) = f(x)^{-1}\sqrt{nh}\widehat{g}(x) + o _ {p}(1)\sqrt{nh}\widehat{g}(x) + o _ {p}(1)\sqrt{nh}\widehat{g} _ {1}(x) = f(x)^{-1}\sqrt{nh}\widehat{g}(x) + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, R _ {K}\sigma^{2}(x)/f(x))$ by the NW CLT for $\sqrt{nh}\widehat{g}(x)$ and `Theorem 6.7`. Footnote 6's weakened bandwidth condition should read $n h^{9} = o(1)$, not $n h^{9} = O(1)$: with $m^{(4)}$ and $f^{(3)}$ continuous and $K$ symmetric, the bias remainder after $h^{2}B(x)$ is $O(h^{4})$, so $\sqrt{nh}\thinspace O(h^{4}) = O(\sqrt{nh^{9}})$ vanishes only when $nh^{9} \to 0$; under $n h^{9} = O(1)$ alone the centring must also include the $h^{4}$ bias term.

**Note.** Section 19.26 proves asymptotic normality for the Nadaraya-Watson estimator under the bounded-support kernel assumption stated at the start of Section 19.26. For the local linear estimator, the text after the theorem refers to Fan and Gijbels (1996). Footnote 6 remarks that the bandwidth rate condition $n h^5 = O(1)$ can be weakened if higher-order smoothness conditions are imposed (for example, to $n h^9 = O(1)$ when $m^{(4)}(x)$ and $f^{(3)}(x)$ are continuous). Section 19.13 Asymptotic Distribution. Source passage: Ch_19/Ch_19.md, lines 556-578; proof lines 1153-1205; manuscript p. 688.

**Note (references).** (1) Fan, Jianqing and Irene Gijbels (1996): *Local Polynomial Modelling and Its Applications*, Chapman-Hall. · [Digital reprint DOI 10.1201/9780203748725](https://doi.org/10.1201/9780203748725) · [Print ISBN 0-412-98321-4](https://openlibrary.org/isbn/0412983214) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/NormalLimits.lean#L113-L273)
