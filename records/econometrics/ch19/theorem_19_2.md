[Econometrics: records](../README.md) / [`ch19`](README.md)

### Theorem 19.2

**Depends on:** Assumption 19.1, Definition 19.1, Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Result (19.7 finite-sample conditional variance of Nadaraya-Watson estimator), Definition (19.16 variance estimators and standard errors for kernel regression), hansen_2022_probabilitystatistics :: Theorem 17.6

**Regime.** i.i.d. sample; bounded second-order kernel K; inherited: Assumption 19.1, Definition 19.1

**Delivers.** asymptotic conditional variance R_K sigma^2(x) / (f(x) n h) + o_p((n h)^{-1}) for both Nadaraya-Watson and local linear estimators

**Statement.**
**Theorem 19.2** Under Assumption 19.1,

1. $\mathop{\mathrm{var}}\nolimits\left[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿\right]=\frac{R _ {K} \sigma^{2}(x)}{f(x) n h}+o _ {p}\left(\frac{1}{n h}\right)$.
2. $\mathop{\mathrm{var}}\nolimits\left[\widehat{m} _ {\mathrm{LL}}(x) \mid 𝑿\right]=\frac{R _ {K} \sigma^{2}(x)}{f(x) n h}+o _ {p}\left(\frac{1}{n h}\right)$.
In these expressions

$$
    R _ {K}=\int _ {-\infty}^{\infty} K(u)^{2} d u
$$

is the **roughness** of the kernel $K(u)$.

**Referenced equations:**

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿\right]=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)^{2} \sigma^{2}\left(X _ {i}\right)}{\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)\right)^{2}} . \qquad (19.4)
$$

$$
    \widehat{f}(x)=\frac{1}{n b} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{b}\right) \qquad (19.19)
$$

**Proof.**
**Proof of Theorem 19.2.1.** Equation (19.4) states that

$$
    n h \mathop{\mathrm{var}}\nolimits\left[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿\right]=\frac{\widehat{v}(x)}{\widehat{f}(x)^{2}}
$$

where

$$
    \widehat{v}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)^{2} \sigma^{2}\left(X _ {i}\right)
$$

and $\widehat{f}(x)$ is the estimator (19.19) of $f(x)$. Theorem 17.6 of *Probability and Statistics for Economists* established $\widehat{f}(x) \underset{p}{\longrightarrow} f(x)$. The proof is completed by showing $\widehat{v}(x) \underset{p}{\longrightarrow} R _ {K} \sigma^{2}(x) f(x)$.

First, writing the expectation as an integral with respect to $f(x)$, making the change-of-variables $v=x+h u$, and appealing to the continuity of $\sigma^{2}(x)$ and $f(x)$ at $x$,

$$
    \begin{aligned}
    𝔼[\widehat{v}(x)] & =\int _ {-\infty}^{\infty} \frac{1}{h} K\left(\frac{v-x}{h}\right)^{2} \sigma^{2}(v) f(v) d v \cr
    & =\int _ {-\infty}^{\infty} K(u)^{2} \sigma^{2}(x+h u) f(x+h u) d u \cr
    & =\int _ {-\infty}^{\infty} K(u)^{2} \sigma^{2}(x) f(x)+o(1) \cr
    & =R _ {K} \sigma^{2}(x) f(x) .
    \end{aligned}
$$

Second, because $\widehat{v}(x)$ is an average of independent random variables and the variance is smaller than the second moment

$$
    \begin{aligned}
    n h \mathop{\mathrm{var}}\nolimits[\widehat{v}(x)] & =\frac{1}{h} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right)^{2} \sigma^{2}(X)\right] \cr
    & \leq \frac{1}{h} \int _ {-\infty}^{\infty} K\left(\frac{v-x}{h}\right)^{4} \sigma^{4}(v) f(v) d v \cr
    & =\int _ {-\infty}^{\infty} K(u)^{4} \sigma^{4}(x+h u) f(x+h u) d u \cr
    & \leq \bar{K}^{2} R _ {k} \sigma^{4}(x) f(x)+o(1)
    \end{aligned}
$$

so $\mathop{\mathrm{var}}\nolimits[\widehat{v}(x)] \rightarrow 0$.

We deduce from Markov's inequality that $\widehat{v}(x) \underset{p}{\longrightarrow} R _ {K} \sigma^{2}(x) f(x)$, completing the proof.

**Note (printed slip).** In the proof, the expansion of $𝔼[\widehat{v}(x)]$ omits $d u$ in $\int _ {-\infty}^{\infty} K(u)^2 \sigma^2(x) f(x) + o(1)$ and drops $+ o(1)$ on the final line $= R _ K \sigma^2(x) f(x)$.

**Note (printed slip).** In the proof, the upper bound for $nh\mathop{\mathrm{var}}\nolimits[\widehat{v}(x)]$ prints $R _ k$ with a lowercase subscript; read $R _ K$.

**Note (addendum).** Mathematical completion (rigorous details for Part 1 and omitted proof of Part 2): Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d., `Assumption 19.1` holds, and $K$ satisfies `Definition 19.1` (variance normalization `Definition 19.2` is not required for either part; if $K$ has unbounded support, assume $𝔼[\sigma^{2}(X)] \lt \infty$ and $\lim _ {\vert u\vert\to\infty}\vert u\vert^{3}K(u)^{2} = 0$, which holds for $K = \phi$, and truncate sums at $\vert X _ {i} - x\vert \le \delta$ via `Theorem 6.1`). (1) *Part 1 (NW details)*: On $[x - \delta, x + \delta] \subset 𝒩$, continuity of $\sigma^{2}$ and $f$ implies $\sup _ {\vert u\vert\le a}\vert\sigma^{2}(x + hu)f(x + hu) - \sigma^{2}(x)f(x)\vert \to 0$ as $h \to 0$, justifying $𝔼[\widehat{v}(x)] = R _ {K}\sigma^{2}(x)f(x) + o(1)$ and $nh\mathop{\mathrm{var}}\nolimits[\widehat{v}(x)] \le \bar{K}^{2}R _ {K}\sigma^{4}(x)f(x) + o(1)$; Markov's inequality gives $\widehat{v}(x) \xrightarrow{p} R _ {K}\sigma^{2}(x)f(x)$, and since $\widehat{f}(x) \xrightarrow{p} f(x) \gt 0$ (`hansen_2022_probabilitystatistics :: Theorem 17.6`), `Theorem 6.6` yields $nh\mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿] = \widehat{v}(x)/\widehat{f}(x)^{2} \xrightarrow{p} R _ {K}\sigma^{2}(x)/f(x)$ on $\lbrace\widehat{f}(x) \gt 0\rbrace$ ($ℙ \to 1$). (2) *Omitted proof of Part 2 (LL)* (Ruppert and Wand (1994, Theorem 2.1)): By `Result (19.16 exact conditional variance of local polynomial estimator)` at $p = 1$ with $𝑨 _ {h} = \mathop{\mathrm{diag}}\nolimits(1, h)$ and $U _ {i} = (X _ {i} - x)/h$, on $\lbrace\det 𝑺 _ {n} \gt 0\rbrace$ we have $nh\mathop{\mathrm{var}}\nolimits[\widehat{m} _ {\mathrm{LL}}(x) \mid 𝑿] = e _ {1}^{\prime}𝑺 _ {n}^{-1}𝑻 _ {n}𝑺 _ {n}^{-1}e _ {1}$, where

$$
    𝑺 _ {n} = (nh)^{-1}\sum _ {i=1}^{n} K(U _ {i})\begin{pmatrix} 1 & U _ {i} \cr U _ {i} & U _ {i}^{2} \end{pmatrix}
$$

and

$$
    𝑻 _ {n} := (nh)^{-1}\sum _ {i=1}^{n} K(U _ {i})^{2}\sigma^{2}(X _ {i})\begin{pmatrix} 1 & U _ {i} \cr U _ {i} & U _ {i}^{2} \end{pmatrix} .
$$

Under `Assumption 19.1` alone (without differentiability of $m$, $f$, or $\sigma^{2}$), $𝔼[(nh)^{-1}\sum _ {i=1}^{n} U _ {i}^{r}K(U _ {i})] = \int u^{r}K(u)f(x + hu)\thinspace du = f(x)\int u^{r}K(u)\thinspace du + o(1)$ and $\mathop{\mathrm{var}}\nolimits[(nh)^{-1}\sum _ {i=1}^{n} U _ {i}^{r}K(U _ {i})] = O((nh)^{-1})$ for $r \in \lbrace0, 1, 2\rbrace$, so $𝑺 _ {n} \xrightarrow{p} f(x)\mathop{\mathrm{diag}}\nolimits(1, \kappa _ {2}(K)) \gt 0$ ($\kappa _ {2}(K) = \int u^{2}K(u)\thinspace du \gt 0$, $\int u K(u)\thinspace du = 0$). Analogously, for $r \in \lbrace0, 1, 2\rbrace$, $𝔼[(nh)^{-1}\sum _ {i=1}^{n} U _ {i}^{r}K(U _ {i})^{2}\sigma^{2}(X _ {i})] = \int u^{r}K(u)^{2}\sigma^{2}(x + hu)f(x + hu)\thinspace du = \sigma^{2}(x)f(x)\int u^{r}K(u)^{2}\thinspace du + o(1)$ and its variance is $O((n h)^{-1})$, so symmetry $K(-u)^{2} = K(u)^{2}$ ($\int u K(u)^{2}\thinspace du = 0$) gives $𝑻 _ {n} \xrightarrow{p} \sigma^{2}(x)f(x)\mathop{\mathrm{diag}}\nolimits(R _ {K}, \int u^{2}K(u)^{2}\thinspace du)$. Because both limit matrices are diagonal, `Theorem 6.6` gives $e _ {1}^{\prime}𝑺 _ {n}^{-1}𝑻 _ {n}𝑺 _ {n}^{-1}e _ {1} \xrightarrow{p} f(x)^{-2}\cdot\sigma^{2}(x)f(x)R _ {K} = R _ {K}\sigma^{2}(x)/f(x)$, explaining why local slope estimation does not inflate the interior asymptotic variance of $\widehat{m} _ {\mathrm{LL}}(x)$ relative to $\widehat{m} _ {\mathrm{nw}}(x)$.

**Note.** Section 19.26 proves part 1 (for the Nadaraya-Watson estimator) under the bounded-support kernel assumption stated at the start of Section 19.26. For part 2 (the local linear estimator), the text after the theorem refers to Fan and Gijbels (1996). Section 19.7 Asymptotic Variance. Source passage: Ch_19/Ch_19.md, lines 264-272; proof lines 1043-1081; manuscript p. 679.

**Note (references).** (1) Fan, Jianqing and Irene Gijbels (1996): *Local Polynomial Modelling and Its Applications*, Chapman-Hall. · [Digital reprint DOI 10.1201/9780203748725](https://doi.org/10.1201/9780203748725) · [Print ISBN 0-412-98321-4](https://openlibrary.org/isbn/0412983214) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Ruppert, D. and M. P. Wand (1994), "Multivariate locally weighted least squares regression," The Annals of Statistics, 22(3), 1346-1370. · [DOI 10.1214/aos/1176325632](https://doi.org/10.1214/aos/1176325632)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/InteriorLimits.lean#L226-L304)
