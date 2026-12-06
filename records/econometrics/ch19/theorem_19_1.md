[Econometrics: records](../README.md) / [`ch19`](README.md)

### Theorem 19.1

**Depends on:** Assumption 19.1, Definition 19.1, Definition 19.2, Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Definition (19.16 variance estimators and standard errors for kernel regression), hansen_2022_probabilitystatistics :: Theorem 17.6

**Regime.** i.i.d. sample; normalized bounded-support second-order kernel K; m''(x) and f'(x) continuous in neighborhood of x; inherited: Assumption 19.1, Definition 19.1, Definition 19.2

**Delivers.** conditional expectation expansions and O(h^2) asymptotic bias formulas B_nw(x) and B_LL(x) for Nadaraya-Watson and local linear estimators

**Statement.**
**Theorem 19.1** Suppose Assumption 19.1 holds and $m^{\prime \prime}(x)$ and $f^{\prime}(x)$ are continuous in $𝒩$. Then as $n n \rightarrow \infty$ with $h \rightarrow 0$

1. $𝔼\left[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿\right]=m(x)+h^{2} B _ {\mathrm{nw}}(x)+o _ {p}\left(h^{2}\right)+O _ {p}\left(\sqrt{\frac{h}{n}}\right)$
where

$$
    B _ {\mathrm{nw}}(x)=\frac{1}{2} m^{\prime \prime}(x)+f(x)^{-1} f^{\prime}(x) m^{\prime}(x) .
$$

2. $𝔼\left[\widehat{m} _ {\mathrm{LL}}(x) \mid 𝑿\right]=m(x)+h^{2} B _ {\mathrm{LL}}(x)+o _ {p}\left(h^{2}\right)+O _ {p}\left(\sqrt{\frac{h}{n}}\right)$
where

$$
    B _ {\mathrm{LL}}(x)=\frac{1}{2} m^{\prime \prime}(x) .
$$

**Referenced equations:**

$$
    𝔼\left[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿\right]=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) 𝔼\left[Y _ {i} \mid X _ {i}\right]}{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)}=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) m\left(X _ {i}\right)}{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)} . \qquad (19.3)
$$

$$
    \widehat{f}(x)=\frac{1}{n b} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{b}\right) \qquad (19.19)
$$

**Proof.**
**Proof of Theorem 19.1.1.** Equation (19.3) shows that

$$
    𝔼\left[\widehat{m} _ {\mathrm{nw}}(x) \mid 𝑿\right]=m(x)+\frac{\widehat{b}(x)}{\widehat{f}(x)} \qquad (19.27)
$$

where $\widehat{f}(x)$ is the kernel density estimator (19.19) of $f(x)$ with $b=h$ and

$$
    \widehat{b}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)\left(m\left(x _ {i}\right)-m(x)\right) . \qquad (19.28)
$$

Theorem 17.6 of *Probability and Statistics for Economists* established that $\widehat{f}(x) \underset{p}{\longrightarrow} f(x)$. The proof is completed by showing that $\widehat{b}(x)=h^{2} f(x) B _ {\mathrm{nw}}(x)+o _ {p}\left(h^{2}+1 / \sqrt{n h}\right)$.

Since $\widehat{b}(x)$ is a sample average it has the expectation

$$
    \begin{aligned}
    𝔼[\widehat{b}(x)] & =\frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)(m(X)-m(x))\right] \cr
    & =\int _ {-\infty}^{\infty} \frac{1}{h} K\left(\frac{v-x}{h}\right)(m(v)-m(x)) f(v) d v \cr
    & =\int _ {-\infty}^{\infty} K(u)(m(x+h u)-m(x)) f(x+h u) d u .
    \end{aligned} \qquad (19.29)
$$

The second equality writes the expectation as an integral with respect to the density of $X$. The third uses the change-of-variables $v=x+h u$. We next use the two Taylor series expansions

$$
    \begin{aligned}
    m(x+h u)-m(x) & =m^{\prime}(x) h u+\frac{1}{2} m^{\prime \prime}(x) h^{2} u^{2}+o\left(h^{2}\right) \cr
    f(x+h u) & =f(x)+f^{\prime}(x) h u+o(h) .
    \end{aligned} \qquad (19.30)
$$

Inserted into (19.29) we find that (19.29) equals

$$
    \int _ {-\infty}^{\infty} K(u)\left(m^{\prime}(x) h u+\frac{1}{2} m^{\prime \prime}(x) h^{2} u^{2}+o\left(h^{2}\right)\right)\left(f(x)+f^{\prime}(x) h u+o(h)\right) d u \qquad (19.31)
$$

$$
    \begin{aligned}
    & =h\left(\int _ {-\infty}^{\infty} u K(u) d u\right) m^{\prime}(x)(f(x)+o(h)) \cr
    & +h^{2}\left(\int _ {-\infty}^{\infty} u^{2} K(u) d u\right)\left(\frac{1}{2} m^{\prime \prime}(x) f(x)+m^{\prime}(x) f^{\prime}(x)\right) \cr
    & +h^{3}\left(\int _ {-\infty}^{\infty} u^{3} K(u) d u\right) \frac{1}{2} m^{\prime \prime}(x) f^{\prime}(x)+o\left(h^{2}\right) \cr
    & =h^{2}\left(\frac{1}{2} m^{\prime \prime}(x) f(x)+m^{\prime}(x) f^{\prime}(x)\right)+o\left(h^{2}\right) \cr
    & =h^{2} B _ {\mathrm{nw}}(x) f(x)+o\left(h^{2}\right) .
    \end{aligned} \qquad (19.32)
$$

The second equality uses the fact that the kernel $K(x)$ integrates to one, its odd moments are zero, and the kernel variance is one. We have shown that $𝔼[\widehat{b}(x)]=B _ {\mathrm{nw}}(x) f(x) h^{2}+o\left(h^{2}\right)$.

Now consider the variance of $\widehat{b}(x)$. Since $\widehat{b}(x)$ is a sample average of independent components and the variance is smaller than the second moment

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[\widehat{b}(x)] & =\frac{1}{n h^{2}} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right)(m(X)-m(x))\right] \cr
    & \leq \frac{1}{n h^{2}} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2}(m(X)-m(x))^{2}\right] \cr
    & =\frac{1}{n h} \int _ {-\infty}^{\infty} K(u)^{2}(m(x+h u)-m(x))^{2} f(x+h u) d u \cr
    & =\frac{1}{n h} \int _ {-\infty}^{\infty} u^{2} K(u)^{2} d u\left(m^{\prime}(x)\right)^{2} f(x)\left(h^{2}+o(1)\right) \cr
    & \leq \frac{h}{n} \bar{K}\left(m^{\prime}(x)\right)^{2} f(x)+o\left(\frac{h}{n}\right) .
    \end{aligned} \qquad (19.33)
$$

The second equality writes the expectation as an integral. The third uses (19.30). The final inequality uses $K(u) \leq \bar{K}$ from Definition 19.1.1 and the fact that the kernel variance is one. This shows that

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{b}(x)] \leq O\left(\frac{h}{n}\right) .
$$

Together we conclude that

$$
    \widehat{b}(x)=h^{2} f(x) B _ {\mathrm{nw}}(x)+o\left(h^{2}\right)+O _ {p}\left(\sqrt{\frac{h}{n}}\right)
$$

and

$$
    \frac{\widehat{b}(x)}{\widehat{f}(x)}=h^{2} B _ {\mathrm{nw}}(x)+o _ {p}\left(h^{2}\right)+O _ {p}\left(\sqrt{\frac{h}{n}}\right) . \qquad (19.34)
$$

Together with (19.27) this implies Theorem 19.1.1.

**Note (printed slip).** The statement prints 'as $n n \rightarrow \infty$'; read 'as $n \rightarrow \infty$'.

**Note (printed slip).** In the proof, equation (19.28) prints $m(x _ i) - m(x)$ with lowercase $x _ i$; read $m(X _ i) - m(x)$.

**Note (printed slip).** In the proof, the fourth line of (19.33) prints $(h^2 + o(1))$ after expanding $(m(x + h u) - m(x))^2$; read $(h^2 + o(h^2))$ so that multiplying by $(n h)^{-1}$ yields $O(h/n) + o(h/n)$.

**Note (addendum).** Mathematical completion (rigorous details for Part 1 and omitted proof of Part 2): Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d., `Assumption 19.1` holds on an open neighborhood $𝒩$ of $x$ with $m \in C^{2}(𝒩)$ and $f \in C^{1}(𝒩)$, and $K$ satisfies `Definition 19.1` and `Definition 19.2` with compact support $[-a, a]$ (or, for unbounded kernels such as $K = \phi$, assume $𝔼[m(X)^{2}] \lt \infty$ and $\lim _ {\vert u\vert\to\infty}\vert u\vert^{4}K(u) = 0$, splitting integrals into $\lbrace\vert u\vert \le \delta/h\rbrace$ and $\lbrace\vert u\vert \gt \delta/h\rbrace$). To handle zero denominators in finite samples, adopt any measurable fallback (e.g., ${0}$) when $\widehat{f}(x) = 0$ or $\det(𝒁^{\prime}𝑲𝒁) = 0$; since $ℙ(\widehat{f}(x) \gt 0) \to 1$ and $ℙ(\det(𝒁^{\prime}𝑲𝒁) \gt 0) \to 1$ exponentially fast in $n h$, indicator remainders from singular events are $o _ {p}(h^{2})$. (1) *Part 1 (NW details)*: Fix ${\delta \gt 0}$ with $[x - \delta, x + \delta] \subset 𝒩$; for $h \le \delta/a$ and $\vert u\vert \le a$, Taylor's theorem gives $m(x + hu) - m(x) = m'(x)hu + \frac{1}{2}m''(x + \theta _ {1}hu)h^{2}u^{2}$ and $f(x + hu) = f(x) + f'(x + \theta _ {2}hu)hu$ ($\theta _ {1}, \theta _ {2} \in (0, 1){}$), where uniform continuity of $m''$ and $f'$ on $[x - \delta, x + \delta]$ makes $\sup _ {\vert u\vert\le a}\vert m''(x + \theta _ {1}hu) - m''(x)\vert = o(1)$ and $\sup _ {\vert u\vert\le a}\vert f'(x + \theta _ {2}hu) - f'(x)\vert = o(1)$, justifying the integral remainders in (19.31)–(19.33). In passing from $\widehat{b}(x) = h^{2}f(x)B _ {\mathrm{nw}}(x) + o(h^{2}) + O _ {p}(\sqrt{h/n})$ to (19.34), note why deterministic $o(h^{2})$ becomes $o _ {p}(h^{2})$: since $\widehat{f}(x) \xrightarrow{p} f(x) \gt 0$ by `hansen_2022_probabilitystatistics :: Theorem 17.6`, $\frac{\widehat{b}(x)}{\widehat{f}(x)} - h^{2}B _ {\mathrm{nw}}(x) = \frac{\widehat{b}(x) - h^{2}f(x)B _ {\mathrm{nw}}(x)}{\widehat{f}(x)} - h^{2}B _ {\mathrm{nw}}(x)\frac{\widehat{f}(x) - f(x)}{\widehat{f}(x)} = o _ {p}(h^{2}) + O _ {p}(\sqrt{h/n})$ because $h^{2}(\widehat{f}(x) - f(x)) = o _ {p}(h^{2})$ (indeed $O _ {p}(h^{2}/\sqrt{nh}) + o(h^{3}) = o _ {p}(\sqrt{h/n}) + o(h^{2}){}$). (2) *Omitted proof of Part 2 (LL)* (Ruppert and Wand (1994, Theorem 2.1)): Let $𝑨 _ {h} := \mathop{\mathrm{diag}}\nolimits(1, h)$ and $U _ {i} := (X _ {i} - x)/h$, so $Z _ {i}(x) = 𝑨 _ {h}(1, U _ {i})^{\prime}$ and

$$
    𝑺 _ {n} := (nh)^{-1}𝑨 _ {h}^{-1}𝒁^{\prime}𝑲𝒁𝑨 _ {h}^{-1} = \begin{pmatrix} \widehat{\mu} _ {0} & \widehat{\mu} _ {1} \cr \widehat{\mu} _ {1} & \widehat{\mu} _ {2} \end{pmatrix}
$$

with $\widehat{\mu} _ {r} := (nh)^{-1}\sum _ {i=1}^{n} U _ {i}^{r}K(U _ {i})$. Standard kernel moment calculations give $\widehat{\mu} _ {0} = \widehat{f}(x) = f(x) + o(h) + O _ {p}((nh)^{-1/2})$, $\widehat{\mu} _ {1} = h f'(x) + o(h) + O _ {p}((nh)^{-1/2}) = o _ {p}(1)$, $\widehat{\mu} _ {2} = f(x) + o(1) + O _ {p}((nh)^{-1/2})$, and $\widehat{\mu} _ {3} = O(h) + O _ {p}((nh)^{-1/2}) = o _ {p}(1)$ (using $\int u K(u)\thinspace du = \int u^{3}K(u)\thinspace du = 0$ and $\int K(u)\thinspace du = \int u^{2}K(u)\thinspace du = 1$), so $𝑺 _ {n} \xrightarrow{p} f(x)𝑰 _ {2} \gt 0$. Writing $m(X _ {i}) = Z _ {i}(x)^{\prime}\beta(x) + \frac{1}{2}m''(x)h^{2}U _ {i}^{2} + r _ {i}(x)$ with $r _ {i}(x) = \frac{1}{2}(m''(x + \theta _ {i}h U _ {i}) - m''(x))h^{2}U _ {i}^{2}$, exact linear reproduction $(𝒁^{\prime}𝑲𝒁)^{-1}𝒁^{\prime}𝑲𝒁\beta(x) = \beta(x)$ on $\lbrace\det 𝑺 _ {n} \gt 0\rbrace$ cancels $m'(x)(X _ {i} - x)$ identically and yields $𝔼[\widehat{m} _ {\mathrm{LL}}(x) \mid 𝑿] - m(x) = e _ {1}^{\prime}𝑺 _ {n}^{-1}\bigl(\frac{1}{2}h^{2}m''(x)(\widehat{\mu} _ {2}, \widehat{\mu} _ {3})^{\prime} + (\widehat{r} _ {0}, \widehat{r} _ {1})^{\prime}\bigr)$, where $\vert\widehat{r} _ {j}\vert := \vert(nh)^{-1}\sum _ {i=1}^{n} U _ {i}^{j}K(U _ {i})r _ {i}(x)\vert \le \frac{1}{2}\sup _ {\vert v\vert\le ah}\vert m''(x + v) - m''(x)\vert h^{2}(nh)^{-1}\sum _ {i=1}^{n}\vert U _ {i}\vert^{2+j}K(U _ {i}) = o _ {p}(h^{2})$ ($j = 0, 1$). By ${2 \times 2}$ inversion, $e _ {1}^{\prime}𝑺 _ {n}^{-1}(\widehat{\mu} _ {2}, \widehat{\mu} _ {3})^{\prime} = \frac{\widehat{\mu} _ {2}^{2} - \widehat{\mu} _ {1}\widehat{\mu} _ {3}}{\widehat{\mu} _ {0}\widehat{\mu} _ {2} - \widehat{\mu} _ {1}^{2}} = 1 + o _ {p}(1)$, giving $𝔼[\widehat{m} _ {\mathrm{LL}}(x) \mid 𝑿] = m(x) + \frac{1}{2}h^{2}m''(x) + o _ {p}(h^{2})$ (note that because the linear term $m'(x)(X _ {i} - x)$ is annihilated in finite samples, the random design fluctuation for LL is actually $O _ {p}(h^{2}/\sqrt{nh}) = O _ {p}(h^{3/2}/\sqrt{n}) = o _ {p}(\sqrt{h/n})$, strictly sharper than the $O _ {p}(\sqrt{h/n})$ bound inherited from Part 1).

**Note.** Section 19.26 proves part 1 (for the Nadaraya-Watson estimator) under the additional simplifying assumption stated at the start of Section 19.26 that the kernel $K(u)$ has bounded support. For part 2 (the local linear estimator), the text after the theorem refers to Fan and Gijbels (1996). The bias expressions $B _ {\mathrm{nw}}(x)$ and $B _ {\mathrm{LL}}(x)$ omit the factor $\int _ {-\infty}^{\infty} u^2 K(u) du$ because a normalized kernel (Definition 19.2) is maintained, as used explicitly in the proof. Section 19.6 Asymptotic Bias. Source passage: Ch_19/Ch_19.md, lines 220-231; proof lines 960-1041; manuscript p. 677.

**Note (references).** (1) Fan, Jianqing and Irene Gijbels (1996): *Local Polynomial Modelling and Its Applications*, Chapman-Hall. · [Digital reprint DOI 10.1201/9780203748725](https://doi.org/10.1201/9780203748725) · [Print ISBN 0-412-98321-4](https://openlibrary.org/isbn/0412983214) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Ruppert, D. and M. P. Wand (1994), "Multivariate locally weighted least squares regression," The Annals of Statistics, 22(3), 1346-1370. · [DOI 10.1214/aos/1176325632](https://doi.org/10.1214/aos/1176325632)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/InteriorBias.lean#L229-L344)
