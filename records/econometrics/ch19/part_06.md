[Econometrics: records](../README.md) / [`ch19`](../ch19.md) / part 6 of 6

### Definition (19.22 multivariate product kernel and regression estimators)

**Depends on:** Definition 19.1, Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Definition (19.12 cross-validation criterion)

**Statement.**
Our analysis has focused on the case of real-valued $X$ for simplicity, but the methods of kernel regression extend to the multiple regressor case at the cost of a reduced rate of convergence. In this section we consider the case of estimation of the conditional expectation function $𝔼[Y \mid X=x]=m(x)$ where

$$
    X=\left(\begin{array}{c}
    X _ {1} \cr
    \vdots \cr
    X _ {d}
    \end{array}\right) \in ℝ^{d} .
$$

For any evaluation point $x$ and observation $i$ define the kernel weights

$$
    K _ {i}(x)=K\left(\frac{X _ {1 i}-x _ {1}}{h _ {1}}\right) K\left(\frac{X _ {2 i}-x _ {2}}{h _ {2}}\right) \cdots K\left(\frac{X _ {d i}-x _ {d}}{h _ {d}}\right),
$$

a $d$-fold product kernel. The kernel weights $K _ {i}(x)$ assess if the regressor vector $X _ {i}$ is close to the evaluation point $x$ in the Euclidean space $ℝ^{d}$.

These weights depend on a set of $d$ bandwidths, $h _ {j}$, one for each regressor. Given these weights, the Nadaraya-Watson estimator takes the form

$$
    \widehat{m}(x)=\frac{\sum _ {i=1}^{n} K _ {i}(x) Y _ {i}}{\sum _ {i=1}^{n} K _ {i}(x)} .
$$

For the local-linear estimator, define

$$
    Z _ {i}(x)=\binom{1}{X _ {i}-x}
$$

and then the local-linear estimator can be written as $\widehat{m}(x)=\widehat{\alpha}(x)$ where

$$
    \begin{aligned}
    \binom{\widehat{\alpha}(x)}{\widehat{\beta}(x)} & =\left(\sum _ {i=1}^{n} K _ {i}(x) Z _ {i}(x) Z _ {i}(x)^{\prime}\right)^{-1} \sum _ {i=1}^{n} K _ {i}(x) Z _ {i}(x) Y _ {i} \cr
    & =\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1} 𝒁^{\prime} 𝑲 𝒀
    \end{aligned}
$$

where $𝑲=\mathop{\mathrm{diag}}\nolimits\left\lbrace K _ {1}(x), \ldots, K _ {n}(x)\right\rbrace$.

In multiple regressor kernel regression cross-validation remains a recommended method for bandwidth selection. The leave-one-out residuals $\widetilde{e} _ {i}$ and cross-validation criterion $\mathop{\mathrm{CV}}\nolimits\left(h _ {1}, \ldots, h _ {d}\right)$ are defined identically as in the single regressor case. The only difference is that now the CV criterion is a function over the $d$ bandwidths $h _ {1}, \ldots, h _ {d}$. This means that numerical minimization needs to be done more efficiently than by a simple grid search.

Let $f(x)$ denote the marginal density of $X, \sigma^{2}(x)=𝔼\left[e^{2} \mid X=x\right]$ denote the conditional variance of $e=Y-m(X)$, and set $\vert h\vert=h _ {1} h _ {2} \cdots h _ {d}$.

**Note (addendum).** Mathematical completion: Well-posedness requires $h _ {j} \gt 0$ for every $j = 1, \dots, d$ (so $\vert h\vert = \prod _ {j=1}^{d} h _ {j} \gt 0$). If the univariate kernel $K$ satisfies `Definition 19.1` and `Definition 19.2`, Fubini's theorem implies that the $d$-fold product kernel $\boldsymbol{\mathcal{K}}(u) := \prod _ {j=1}^{d} K(u _ {j})$ on $ℝ^{d}$ is bounded ($0 \le \boldsymbol{\mathcal{K}}(u) \le \bar{K}^{d}$), integrates to ${1}$, has vanishing odd-order monomial moments $\int _ {ℝ^{d}} u _ {1}^{\ell _ {1}}\cdots u _ {d}^{\ell _ {d}}\boldsymbol{\mathcal{K}}(u)\thinspace du = 0$ whenever $\ell _ {1} + \dots + \ell _ {d}$ is odd, has identity second-moment matrix $\int _ {ℝ^{d}} u u^{\prime}\boldsymbol{\mathcal{K}}(u)\thinspace du = 𝑰 _ {d}$, and has roughness $\int _ {ℝ^{d}} \boldsymbol{\mathcal{K}}(u)^{2}\thinspace du = R _ {K}^{d}$. For the multivariate local linear estimator, the $(1 + d) \times (1 + d)$ matrix $𝒁^{\prime}𝑲𝒁 = \sum _ {i=1}^{n} K _ {i}(x)Z _ {i}(x)Z _ {i}(x)^{\prime}$ satisfies $c^{\prime}(𝒁^{\prime}𝑲𝒁)c = \sum _ {i=1}^{n} K _ {i}(x)(c _ {0} + c _ {1}^{\prime}(X _ {i} - x))^{2} \ge 0$ for all $c = (c _ {0}, c _ {1}^{\prime})^{\prime} \in ℝ^{1+d}$, and is symmetric positive definite (hence invertible) if and only if the active regressor set $\lbrace X _ {i} : K _ {i}(x) \gt 0\rbrace \subset ℝ^{d}$ is affinely spanning—i.e., lies in no $(d - 1)$-dimensional affine hyperplane of $ℝ^{d}$ (requiring at least $d + 1$ active observations in general position). The single-pass leave-one-out identity $\widetilde{e} _ {i} = \widehat{e} _ {i}/(1 - w _ {ii})$ from `Definition (19.11 nonparametric residuals and leave-one-out prediction errors)` continues to hold in $ℝ^{d}$ with $w _ {ii} = K(0)^{d}e _ {1}^{\prime}(𝒁 _ {i}^{\prime}𝑲 _ {i}𝒁 _ {i})^{-1}e _ {1}$.

**Note.** Section 19.22 Multiple Regressors. Source passage: Ch_19/Ch_19.md, lines 813-854, 857-857; manuscript p. 695-697.

---

### Proposition 19.1

**Depends on:** Definition 19.1, Definition 19.2, Theorem 19.2, Definition (19.22 multivariate product kernel and regression estimators)

**Regime.** d-dimensional regressor X; normalized product kernel; h_j -> 0 and n&#124;h&#124; -> infinity under regularity conditions left unstated; inherited: Definition 19.1, Definition 19.2, Definition (19.22 multivariate product kernel and regression estimators)

**Delivers.** multivariate asymptotic normality sqrt(n&#124;h&#124;)(m-hat(x) - m(x) - sum\_{j=1}^d h_j^2 B_j(x)) ->\_d N(0, R_K^d sigma^2(x) / f(x)) for Nadaraya-Watson and local linear estimators

**Statement.**
**Proposition 19.1** Let $\widehat{m}(x)$ denote either the Nadarya-Watson or Local Linear estimator of $m(x)$. As $n \rightarrow \infty$ and $h _ {j} \rightarrow 0$ such that $n\vert h\vert \rightarrow \infty$,

$$
    \sqrt{n\vert h\vert}\left(\widehat{m}(x)-m(x)-\sum _ {j=1}^{d} \mkern0mu h _ {j}^{2} B _ {j}(x)\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \frac{R _ {K}^{d} \sigma^{2}(x)}{f(x)}\right) .
$$

For the Nadaraya-Watson estimator

$$
    B _ {j}(x)=\frac{1}{2} \frac{\partial^{2}}{\partial x _ {j}^{2}} m(x)+f(x)^{-1} \frac{\partial}{\partial x _ {j}} f(x) \frac{\partial}{\partial x _ {j}} m(x)
$$

and for the Local Linear estimator

$$
    B _ {j}(x)=\frac{1}{2} \frac{\partial^{2}}{\partial x _ {j}^{2}} m(x) .
$$

**Proof.** Not proved in source. The book says: "We do not provide regularity conditions or a formal proof but instead refer interested readers to Fan and Gijbels (1996)."

**Note (addendum).** Mathematical completion (complete regularity hypotheses, missing upper bandwidth rate, and omitted proof): *Exact regularity conditions*: Assume (i) $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. in $ℝ \times ℝ^{d}$ ($d \ge 1$) with $𝔼[e _ {i} \mid X _ {i}] = 0$ and $\sigma^{2}(v) = 𝔼[e^{2} \mid X = v]$, and $X _ {i}$ admits a Lebesgue density $f$ on an open neighborhood $𝒩 \subset ℝ^{d}$ of $x$; (ii) on $𝒩$, $f(x) \gt 0$, $m \in C^{2}(𝒩)$, $f \in C^{1}(𝒩)$, $\sigma^{2}$ is continuous at $x$, and $\sup _ {v \in 𝒩}𝔼[\vert e\vert^{r} \mid X = v] \le \bar{\sigma} \lt \infty$ for some $r \gt 2$; (iii) $K$ satisfies `Definition 19.1` and `Definition 19.2` with compact support $[-a, a]$ (or $𝔼\vert Y\vert \lt \infty$ and $\lim _ {\vert u\vert\to\infty}\vert u\vert^{4}K(u) = 0$); and (iv) $h _ {j} = h _ {n,j} \gt 0$ satisfy $h _ {j} \to 0$ ($1 \le j \le d$), $n\vert h\vert = n\prod _ {j=1}^{d} h _ {j} \to \infty$, **and the omitted upper bandwidth rate** $n\vert h\vert\bigl(\sum _ {j=1}^{d} h _ {j}^{2}\bigr)^{2} = O(1)$ (equivalently $n\vert h\vert h _ {j}^{4} = O(1)$ for every $j = 1, \dots, d$, generalizing $n h^{5} = O(1)$ in (19.15)). Without $n\vert h\vert(\sum _ {j=1}^{d} h _ {j}^{2})^{2} = O(1)$, the statement is false even for $C^{\infty}$ functions: at $d = 1$, $x = 0$, $X \sim U[-1, 1]$, $m(v) = v^{4}$, $e \sim \mathrm{N}(0, 1)$, and $h _ {1} = (\log n)^{-1}$, both $h _ {1} \to 0$ and $n h _ {1} \to \infty$ hold and $B _ {1}(0) = 0$, yet the fourth-order bias is $c h _ {1}^{4}$ ($c \gt 0$) so $\sqrt{n h _ {1}}(\widehat{m}(0) - m(0) - 0) \asymp n^{1/2}(\log n)^{-9/2} \to +\infty$ instead of converging to $\mathrm{N}(0, 2R _ {K})$. *Omitted proof* (Ruppert and Wand (1994, Theorem 2.1); Li and Racine (2007, Theorem 2.2 and Theorem 2.7)): Set $𝑯^{1/2} := \mathop{\mathrm{diag}}\nolimits(h _ {1}, \dots, h _ {d})$ ($\det 𝑯^{1/2} = \vert h\vert$), $\eta _ {2} := \sum _ {j=1}^{d} h _ {j}^{2} = \mathop{\mathrm{tr}}\nolimits(𝑯) \to 0$, $U _ {i} := 𝑯^{-1/2}(X _ {i} - x) \in ℝ^{d}$, and $\boldsymbol{\mathcal{K}}(u) := \prod _ {j=1}^{d} K(u _ {j})$. First, $\widehat{f}(x) := (n\vert h\vert)^{-1}\sum _ {i=1}^{n}\boldsymbol{\mathcal{K}}(U _ {i})$ has $𝔼[\widehat{f}(x)] = \int _ {ℝ^{d}}\boldsymbol{\mathcal{K}}(u)f(x + 𝑯^{1/2}u)\thinspace du = f(x) + o(\eta _ {2}^{1/2})$ (using $\int u\boldsymbol{\mathcal{K}}(u)\thinspace du = 𝟎$) and $\mathop{\mathrm{var}}\nolimits[\widehat{f}(x)] \le (n\vert h\vert)^{-1}(R _ {K}^{d}f(x) + o(1)) \to 0$, so $\widehat{f}(x) \xrightarrow{p} f(x) \gt 0$. Second, for $\widehat{g}(x) := (n\vert h\vert)^{-1}\sum _ {i=1}^{n}\boldsymbol{\mathcal{K}}(U _ {i})e _ {i}$, $Y _ {ni} := \vert h\vert^{-1/2}\boldsymbol{\mathcal{K}}(U _ {i})e _ {i}$ are i.i.d. across $i$ with $𝔼[Y _ {n i}] = 0$, $\mathop{\mathrm{var}}\nolimits[Y _ {ni}] = \int _ {ℝ^{d}}\boldsymbol{\mathcal{K}}(u)^{2}\sigma^{2}(x + 𝑯^{1/2}u)f(x + 𝑯^{1/2}u)\thinspace du = R _ {K}^{d}\sigma^{2}(x)f(x) + o(1)$, and $𝔼\vert Y _ {ni}\vert^{r} \le \vert h\vert^{-(r-2)/2}\bar{K}^{d(r-2)}\bar{\sigma}(R _ {K}^{d}f(x) + o(1))$ for large $n$; hence the Lyapunov/Lindeberg condition in `Theorem 6.4` holds with rate $O((n\vert h\vert)^{-(r-2)/2}) \to 0$ (when $\sigma^{2}(x) \gt 0$, and trivially in probability when $\sigma^{2}(x) = 0$), yielding $\sqrt{n\vert h\vert}\widehat{g}(x) \xrightarrow{d} \mathrm{N}(0, R _ {K}^{d}\sigma^{2}(x)f(x))$. Third, for **NW**, $\widehat{b}(x) := (n\vert h\vert)^{-1}\sum _ {i=1}^{n}\boldsymbol{\mathcal{K}}(U _ {i})(m(X _ {i}) - m(x))$ has $𝔼[\widehat{b}(x)]$ ${} = \int _ {ℝ^{d}}\boldsymbol{\mathcal{K}}(u)\bigl(\nabla m(x)^{\prime}𝑯^{1/2}u + \frac{1}{2}u^{\prime}𝑯^{1/2}\nabla^{2}m(x)𝑯^{1/2}u + o(\eta _ {2}\Vert u\Vert^{2})\bigr)\bigl(f(x) + \nabla f(x)^{\prime}𝑯^{1/2}u + o(\eta _ {2}^{1/2}\Vert u\Vert)\bigr)du$ ${} = f(x)\cdot\frac{1}{2}\mathop{\mathrm{tr}}\nolimits(𝑯\nabla^{2}m(x)) + \nabla m(x)^{\prime}𝑯\nabla f(x) + o(\eta _ {2})$ ${} = f(x)\sum _ {j=1}^{d} h _ {j}^{2}B _ {j,\mathrm{nw}}(x) + o(\eta _ {2})$ (all mixed partial terms $j \ne \ell$ vanish because $\int u u^{\prime}\boldsymbol{\mathcal{K}}(u)\thinspace du = 𝑰 _ {d}$ is diagonal!) and $\mathop{\mathrm{var}}\nolimits[\widehat{b}(x)] \le (n\vert h\vert)^{-1}\int\boldsymbol{\mathcal{K}}(u)^{2}(\nabla m(x)^{\prime}𝑯^{1/2}u)^{2}f(x)\thinspace du + o(\eta _ {2}/(n\vert h\vert)) = O(\eta _ {2}/(n\vert h\vert))$; thus $\sqrt{n\vert h\vert}(\widehat{b}(x)/\widehat{f}(x) - \sum _ {j=1}^{d} h _ {j}^{2}B _ {j,\mathrm{nw}}(x)) = o _ {p}(\sqrt{n\vert h\vert}\eta _ {2}) + O _ {p}(\eta _ {2}^{1/2}) = o _ {p}(1)$ under $n\vert h\vert\eta _ {2}^{2} = O(1)$, and `Theorem 6.7` gives the NW limit. Fourth, for **LL**, set $𝑨 _ {h} := \mathop{\mathrm{diag}}\nolimits(1, 𝑯^{1/2}) \in ℝ^{(1+d)\times(1+d)}$; then

$$
    𝑺 _ {n} := (n\vert h\vert)^{-1}𝑨 _ {h}^{-1}𝒁^{\prime}𝑲𝒁𝑨 _ {h}^{-1} = \begin{pmatrix} \widehat{f}(x) & \widehat{𝒔} _ {1}^{\prime} \cr \widehat{𝒔} _ {1} & \widehat{𝑺} _ {2} \end{pmatrix}
$$

satisfies $\widehat{𝒔} _ {1} = (n\vert h\vert)^{-1}\sum _ {i=1}^{n}\boldsymbol{\mathcal{K}}(U _ {i})U _ {i} = 𝑯^{1/2}\nabla f(x) + o(\eta _ {2}^{1/2}) + O _ {p}((n\vert h\vert)^{-1/2}) = O _ {p}(\eta _ {2}^{1/2} + (n\vert h\vert)^{-1/2})$ and $\widehat{𝑺} _ {2} = (n\vert h\vert)^{-1}\sum _ {i=1}^{n}\boldsymbol{\mathcal{K}}(U _ {i})U _ {i}U _ {i}^{\prime} = f(x)𝑰 _ {d} + o _ {p}(1)$, so $𝑺 _ {n} \xrightarrow{p} f(x)𝑰 _ {1+d} \gt 0$ and $e _ {1}^{\prime}𝑺 _ {n}^{-1} = (f(x)^{-1} + o _ {p}(1),\thinspace O _ {p}(\eta _ {2}^{1/2} + (n\vert h\vert)^{-1/2})𝟏 _ {d}^{\prime})$. Exact annihilation of $m(x) + \nabla m(x)^{\prime}(X _ {i} - x)$ on $\lbrace\det 𝑺 _ {n} \gt 0\rbrace$ leaves $\widehat{m} _ {\mathrm{LL}}(x) - m(x) = e _ {1}^{\prime}𝑺 _ {n}^{-1}(\widehat{𝒒}(x) + \widehat{𝒓}(x) + \widehat{𝒈} _ {\mathrm{LL}}(x))$, where $\widehat{q} _ {0}(x) = \frac{1}{2}(n\vert h\vert)^{-1}\sum _ {i=1}^{n}\boldsymbol{\mathcal{K}}(U _ {i})U _ {i}^{\prime}𝑯^{1/2}\nabla^{2}m(x)𝑯^{1/2}U _ {i} = \frac{1}{2}f(x)\sum _ {j=1}^{d} h _ {j}^{2}\frac{\partial^{2}m(x)}{\partial x _ {j}^{2}} + o _ {p}(\eta _ {2}) + O _ {p}(\eta _ {2}(n\vert h\vert)^{-1/2})$, $\widehat{𝒒} _ {1}(x) = \frac{1}{2}(n\vert h\vert)^{-1}\sum _ {i=1}^{n}\boldsymbol{\mathcal{K}}(U _ {i})(U _ {i}^{\prime}𝑯^{1/2}\nabla^{2}m(x)𝑯^{1/2}U _ {i})U _ {i} = O _ {p}(\eta _ {2}^{3/2} + \eta _ {2}(n\vert h\vert)^{-1/2})$ (since third-order moments of $\boldsymbol{\mathcal{K}}$ vanish), $\Vert\widehat{𝒓}(x)\Vert = o _ {p}(\eta _ {2})$, and $\widehat{𝒈} _ {\mathrm{LL}}(x) = (\widehat{g}(x), O _ {p}((n\vert h\vert)^{-1/2})𝟏 _ {d}^{\prime})^{\prime}$. Multiplying through by $\sqrt{n\vert h\vert}$ and using $n\vert h\vert\eta _ {2}^{2} = O(1)$ gives $\sqrt{n\vert h\vert}(\widehat{m} _ {\mathrm{LL}}(x) - m(x) - \sum _ {j=1}^{d} h _ {j}^{2}B _ {j,\mathrm{LL}}(x)) = f(x)^{-1}\sqrt{n\vert h\vert}\widehat{g}(x) + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, R _ {K}^{d}\sigma^{2}(x)/f(x))$.

**Note.** Section 19.22 Multiple Regressors. Source passage: Ch_19/Ch_19.md, lines 859-875; manuscript p. 697.

**Note (references).** (1) Fan, Jianqing and Irene Gijbels (1996): *Local Polynomial Modelling and Its Applications*, Chapman-Hall. · [Digital reprint DOI 10.1201/9780203748725](https://doi.org/10.1201/9780203748725) · [Print ISBN 0-412-98321-4](https://openlibrary.org/isbn/0412983214) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Ruppert, D. and M. P. Wand (1994), "Multivariate locally weighted least squares regression," The Annals of Statistics, 22(3), 1346-1370. · [DOI 10.1214/aos/1176325632](https://doi.org/10.1214/aos/1176325632)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/MultivariateKernelLimit.lean#L109-L154)

---

### Definition (19.23 multivariate AIMSE)

**Depends on:** Definition (19.8 AMSE and AIMSE), Definition (19.22 multivariate product kernel and regression estimators)

**Statement.**
When $X$ is vector-valued we define the AIMSE as the integral of the squared bias plus variance, integrating with respect to $f(x) w(x)$ where $w(x)$ is an integrable weight function. For notational simplicity consider the case that there is a single common bandwidth $h$. In this case the AIMSE of $\widehat{m}(x)$ equals

$$
    \mathop{\mathrm{AIMSE}}\nolimits=h^{4} \int _ {S}\left(\sum _ {j=1}^{d} B _ {j}(x)\right)^{2} f(x) w(x) d x+\frac{R _ {K}^{d}}{n h^{d}} \int _ {S} \sigma^{2}(x) w(x) d x .
$$

We see that the squared bias is of order $h^{4}$, the same as in the single regressor case. The variance, however, is of larger order $\left(n h^{d}\right)^{-1}$.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$, $h \gt 0$, and Borel-measurable $w : S \to [0, \infty)$ such that $\bar{B} _ {d} := \int _ {S}\bigl(\sum _ {j=1}^{d} B _ {j}(x)\bigr)^{2}f(x)w(x)\thinspace dx \lt \infty$ and $\bar{\sigma}^{2} := \int _ {S}\sigma^{2}(x)w(x)\thinspace dx \lt \infty$. Notice that for multivariate local linear regression with isotropic bandwidth $h _ {1} = \dots = h _ {d} = h$, $\sum _ {j=1}^{d} B _ {j,\mathrm{LL}}(x) = \frac{1}{2}\sum _ {j=1}^{d}\frac{\partial^{2}m(x)}{\partial x _ {j}^{2}} = \frac{1}{2}\Delta m(x)$ is half the Laplacian of $m$; thus for $d \ge 2$, $\bar{B} _ {d}$ can vanish even for genuinely nonlinear **harmonic** functions (such as $m(x _ {1}, x _ {2}) = x _ {1}^{2} - x _ {2}^{2}$ on $ℝ^{2}$, where $\frac{\partial^{2}m}{\partial x _ {1}^{2}} + \frac{\partial^{2}m}{\partial x _ {2}^{2}} = 2 - 2 = 0$ cancels the $O(h^{2})$ leading bias under equal bandwidths, though not under distinct coordinate bandwidths $h _ {1} \ne h _ {2}$ where $\mathop{\mathrm{AIMSE}}\nolimits(h _ {1}, \dots, h _ {d}) = \int _ {S}(\sum _ {j=1}^{d} h _ {j}^{2}B _ {j}(x))^{2}f(x)w(x)\thinspace dx + \frac{R _ {K}^{d}\bar{\sigma}^{2}}{n h _ {1}\cdots h _ {d}}$).

**Note.** Section 19.23 Curse of Dimensionality. Source passage: Ch_19/Ch_19.md, lines 883-889; manuscript p. 697-698.

---

### Theorem 19.11

**Depends on:** Proposition 19.1, Definition (19.23 multivariate AIMSE), Exercise 19.6

**Regime.** d-dimensional regressor X with common bandwidth h minimizing multivariate AIMSE; inherited: Proposition 19.1, Definition (19.23 multivariate AIMSE)

**Delivers.** AIMSE-optimal bandwidth rate h ~ n^{-1/(4+d)} and optimal AIMSE convergence rate O(n^{-4/(4+d)})

**Statement.**
**Theorem 19.11** For vector-valued $X$ the bandwidth which minimizes the AIMSE is of order $h \sim n^{-1 /(4+d)}$. With $h \sim n^{-1 /(4+d)}$ then $\mathop{\mathrm{AIMSE}}\nolimits=O\left(n^{-4 /(4+d)}\right)$.

**Proof.** Not proved in source. The book says: "See Exercise 19.6."

**Note (addendum).** Mathematical completion (omitted proof and Stone–Tsybakov minimax optimality): Assume $d \ge 1$, $n \ge 1$, $0 \lt R _ {K} \lt \infty$, $0 \lt \bar{\sigma}^{2} := \int _ {S}\sigma^{2}(x)w(x)\thinspace dx \lt \infty$, and strictly positive integrated squared bias $0 \lt \bar{B} _ {d} := \int _ {S}\bigl(\sum _ {j=1}^{d} B _ {j}(x)\bigr)^{2}f(x)w(x)\thinspace dx \lt \infty$ (if $\bar{B} _ {d} = 0$, e.g. $m(x _ {1}, x _ {2}) = x _ {1}^{2} - x _ {2}^{2}$ under isotropic LL, $\mathop{\mathrm{AIMSE}}\nolimits(h) = R _ {K}^{d}\bar{\sigma}^{2}(n h^{d})^{-1}$ is strictly decreasing on $(0, \infty)$ with no finite minimizer). *Proof*: On $(0, \infty)$, $A _ {d}(h) := h^{4}\bar{B} _ {d} + R _ {K}^{d}\bar{\sigma}^{2}n^{-1}h^{-d}$ is smooth with $\lim _ {h \downarrow 0} A _ {d}(h) = \lim _ {h \to \infty} A _ {d}(h) = +\infty$, $A _ {d}'(h) = 4\bar{B} _ {d}h^{3} - d R _ {K}^{d}\bar{\sigma}^{2}n^{-1}h^{-(d+1)} = h^{-(d+1)}(4\bar{B} _ {d}h^{4+d} - d R _ {K}^{d}\bar{\sigma}^{2}n^{-1})$, and $A _ {d}''(h) = 12\bar{B} _ {d}h^{2} + d(d + 1)R _ {K}^{d}\bar{\sigma}^{2}n^{-1}h^{-(d+2)} \gt 0$ for all $h \gt 0$. By strict convexity, the unique root $h _ {0} = \bigl(\frac{d R _ {K}^{d}\bar{\sigma}^{2}}{4\bar{B} _ {d}}\bigr)^{1/(4+d)}n^{-1/(4+d)}$ of $A _ {d}'(h) = 0$ is the unique global minimizer on $(0, \infty)$, achieving $A _ {d}(h _ {0}) = \bigl(1 + \frac{4}{d}\bigr)\bar{B} _ {d}^{d/(4+d)}\bigl(\frac{d R _ {K}^{d}\bar{\sigma}^{2}}{4}\bigr)^{4/(4+d)}n^{-4/(4+d)}$. More generally, for any sequence $h _ {n}$ with $0 \lt c _ {1} \le n^{1/(4+d)}h _ {n} \le c _ {2} \lt \infty$, we have $h _ {n} \to 0$, $n h _ {n}^{d} \ge c _ {1}^{d}n^{4/(4+d)} \to \infty$, $n h _ {n}^{d}(h _ {n}^{2})^{2} = (n^{1/(4+d)}h _ {n})^{4+d} \le c _ {2}^{4+d} = O(1)$ (satisfying all bandwidth conditions of `Proposition 19.1`), and $A _ {d}(h _ {n}) \le (c _ {2}^{4}\bar{B} _ {d} + c _ {1}^{-d}R _ {K}^{d}\bar{\sigma}^{2})n^{-4/(4+d)} = O(n^{-4/(4+d)})$. Furthermore, by Stone (1982, Theorem 1) for general $d$ (Stone (1980) gives the corresponding pointwise rates; for $d = 1$, compare Tsybakov (2009, Theorem 2.8), an $L _ {2}$ lower bound, and Tsybakov (2009, Corollary 2.2), the pointwise rate under equidistant design), over any Hölder or Sobolev ball $\Sigma(s, L)$ of smoothness $s \gt 0$ on $[0, 1]^{d}$ under Gaussian/regular noise, the minimax $L^{2}$-risk satisfies $\inf _ {\widetilde{m} _ {n}}\sup _ {m \in \Sigma(s, L)}𝔼\Vert\widetilde{m} _ {n} - m\Vert _ {L^{2}}^{2} \asymp n^{-2s/(2s+d)}$ ($= n^{-4/(4+d)}$ at $s = 2$), proving that the curse-of-dimensionality rate $O(n^{-4/(4+d)})$ is information-theoretically unimprovable over $C^{2}$ regression functions.

**Note.** The book defers the proof to Exercise 19.6, which is marked UNVERIFIED (an exercise posed without a solution). Section 19.23 Curse of Dimensionality. Source passage: Ch_19/Ch_19.md, lines 895-895; manuscript p. 698.

**Note (references).** (1) Stone, Charles J. (1980): “Optimal rates of convergence for nonparametric estimators,” *The Annals of Statistics*, 8, 1348-1360. · [DOI 10.1214/aos/1176345206](https://doi.org/10.1214/aos/1176345206) (2) Stone, Charles J. (1982): “Optimal global rates of convergence for nonparametric regression,” *The Annals of Statistics*, 10, 1040-1053. · [DOI 10.1214/aos/1176345969](https://doi.org/10.1214/aos/1176345969) (3) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/BandwidthAndRoughness.lean#L154-L182). Also: [`theorem_19_11_bounded_ratio`](../../../lean/Hansen_METRICS/Ch19/BandwidthAndRoughness.lean#L184-L219)

---

### Definition (19.23 curse of dimensionality)

**Depends on:** Definition (19.22 multivariate product kernel and regression estimators)

**Statement.**
This phenomenon - that the rate of convergence of nonparametric estimation decreases as the dimension increases - is called the **curse of dimensionality**. It is common across most nonparametric estimation problems and is not specific to kernel regression.

**Note.** Section 19.23 Curse of Dimensionality. Source passage: Ch_19/Ch_19.md, lines 901-901; manuscript p. 698.

---

### Definition (19.24 partially linear regression model)

**Depends on:** Definition (19.1 nonparametric regression model)

**Statement.**
To handle discrete regressors and/or reduce the dimensionality we can separate the regression function into a nonparametric and a parametric part. Let the regressors be partitioned as $(X, Z)$ where $X$ and $Z$ are $d$- and $k$-dimensional, respectively. A **partially linear regression model** is

$$
    \begin{aligned}
    Y & =m(X)+Z^{\prime} \beta+e \cr
    𝔼[e \mid X, Z] & =0 .
    \end{aligned} \qquad (19.26)
$$

This model combines two elements. One, it specifies that the CEF is **separable** between $X$ and $Z$ (there are no nonparametric interactions). Two, it specifies that the CEF is linear in the regressors $Z$. These are assumptions which may be true or may be false. In practice it is best to think of the assumptions as approximations.

When some regressors are discrete (as is common in econometric applications) they belong in $Z$. The regressors $X$ must be continuously distributed. In typical applications $X$ is either scalar or two-dimensional. This may not be a restriction in practice as many econometric applications only have a small number of continuously distributed regressors.

**Note (addendum).** Mathematical completion (semiparametric identification): Assume $𝔼\vert Y\vert \lt \infty$ and $𝔼\Vert Z\Vert^{2} \lt \infty$ so $𝔼[Y \mid X]$ and $𝔼[Z \mid X]$ exist in $L^{1}$ and $L^{2}$. Separate identification of $(\beta, m)$ in (19.26) fails if $Z \in ℝ^{k}$ contains a constant intercept or any linear combination $c^{\prime}Z$ ($c \in ℝ^{k} \setminus \lbrace0\rbrace$) that coincides almost surely with a measurable function $g(X)$, because $m(X) + Z^{\prime}\beta = (m(X) - g(X)) + Z^{\prime}(\beta + c)$ is observationally equivalent for all $(X, Z)$. Subtracting $𝔼[Y \mid X] = m(X) + 𝔼[Z \mid X]^{\prime}\beta$ from (19.26) yields $Y - 𝔼[Y \mid X] = \widetilde{Z}^{\prime}\beta + e$ with $\widetilde{Z} := Z - 𝔼[Z \mid X]$ and $𝔼[\widetilde{Z}e] = 𝔼[\widetilde{Z}𝔼[e \mid X, Z]] = 𝟎$; hence $\beta$ is uniquely identified (by $\beta = \boldsymbol{\Phi}^{-1}𝔼[\widetilde{Z}(Y - 𝔼[Y \mid X])]$) if and only if the expected conditional covariance matrix $\boldsymbol{\Phi} := 𝔼[\widetilde{Z}\widetilde{Z}^{\prime}] = 𝔼[\mathop{\mathrm{var}}\nolimits(Z \mid X)] \in ℝ^{k \times k}$ is symmetric positive definite ($\boldsymbol{\Phi} \gt 0$; Robinson (1988, Section 3); Li and Racine (2007, Section 7.1.1)), after which $m(X) = 𝔼[Y - Z^{\prime}\beta \mid X]$ is uniquely identified $P _ {X}$-a.s.

**Note.** Section 19.24 Partially Linear Regression. Source passage: Ch_19/Ch_19.md, lines 907-918; manuscript p. 698.

**Note (references).** (1) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (2) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)

---

### Procedure (19.24 Robinson three-step estimator)

**Depends on:** Definition (19.17 pointwise confidence intervals), Definition (19.22 multivariate product kernel and regression estimators), Definition (19.24 partially linear regression model)

**Statement.**
Robinson's estimator replaces the infeasible regression errors by nonparametric counterparts. The result is a three-step estimator.

1. Using nonparametric regression (NW or LL), regress $Y _ {i}$ on $X _ {i}, Z _ {1 i}$ on $X _ {i}, Z _ {2 i}$ on $X _ {i}, \ldots$, and $Z _ {k i}$ on $X _ {i}$, obtaining the fitted values $\widehat{g} _ {0 i}, \widehat{g} _ {1 i}, \ldots$, and $\widehat{g} _ {k i}$.
2. Regress $Y _ {i}-\widehat{g} _ {0 i}$ on $Z _ {1 i}-\widehat{g} _ {1 i}, \ldots, Z _ {k i}-\widehat{g} _ {k i}$ to obtain the coefficient estimate $\widehat{\beta}$ and standard errors.
3. Use nonparametric regression to regress $Y _ {i}-Z _ {i}^{\prime} \widehat{\beta}$ on $X _ {i}$ to obtain the nonparametric estimator $\widehat{m}(x)$ and confidence intervals.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =m(X)+Z^{\prime} \beta+e \cr
    𝔼[e \mid X, Z] & =0 .
    \end{aligned} \qquad (19.26)
$$

**Proof.**
The seminal contribution for estimation of (19.26) is Robinson (1988) who proposed a nonparmametric version of residual regression. His key insight was to see that the nonparametric component can be eliminated by transformation. Take the expectation of equation (19.26) conditional on $X$. This is

$$
    𝔼[Y \mid X]=m(X)+𝔼[Z \mid X]^{\prime} \beta .
$$

Subtract this from (19.26), obtaining

$$
    Y-𝔼[Y \mid X]=(Z-𝔼[Z \mid X])^{\prime} \beta+e .
$$

The model is now a linear regression of the nonparametric regression error $Y-𝔼[Y \mid X]$ on the vector of nonparametric regression errors $Z-𝔼[Z \mid X]$.

**Note (addendum).** Mathematical completion (asymptotic distribution, bandwidth/trimming conditions, and Step-3 oracle equivalence): Assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ are i.i.d. satisfying (19.26) with $𝔼\Vert Z\Vert^{4} \lt \infty$, $𝔼[e^{4}] \lt \infty$, $\boldsymbol{\Phi} := 𝔼[\widetilde{Z}\widetilde{Z}^{\prime}] \gt 0$ ($\widetilde{Z} _ {i} := Z _ {i} - g _ {Z}(X _ {i})$, $g _ {Z}(x) := 𝔼[Z \mid X = x]$), and $\boldsymbol{\Psi} := 𝔼[e^{2}\widetilde{Z}\widetilde{Z}^{\prime}] \lt \infty$. (1) *Step 2* $\sqrt{n}$*-asymptotic normality and* $d \lt 4$ *rate window*: To prevent small random denominators $\widehat{f}(X _ {i})$ in Step 1 when $f _ {X}$ is not bounded away from zero on $\mathop{\mathrm{supp}}\nolimits(X)$, Robinson (1988, Section 3) and Li and Racine (2007, Condition 7.1 and Theorem 7.1) incorporate a trimming indicator $I _ {i} := \mathbb{1}\lbrace\widehat{f}(X _ {i}) \ge b _ {n}\rbrace$ ($b _ {n} \downarrow 0$ slowly; or density weighting in Li and Racine (2007, Theorem 7.2)) into Step 2: $\widehat{\beta} = \bigl(\sum _ {i=1}^{n} I _ {i}(Z _ {i} - \widehat{g} _ {i})(Z _ {i} - \widehat{g} _ {i})^{\prime}\bigr)^{-1}\sum _ {i=1}^{n} I _ {i}(Z _ {i} - \widehat{g} _ {i})(Y _ {i} - \widehat{g} _ {0i})$. Writing $Y _ {i} - \widehat{g} _ {0i} = (Z _ {i} - \widehat{g} _ {i})^{\prime}\beta + (m(X _ {i}) - \widehat{m} _ {i}) + (e _ {i} - \widehat{e} _ {i})$ and $Z _ {i} - \widehat{g} _ {i} = \widetilde{Z} _ {i} + (g _ {Z}(X _ {i}) - \widehat{g} _ {i})$ reveals Neyman orthogonality (Chernozhukov et al. (2018, Theorem 4.1)): because $𝔼[\widetilde{Z} _ {i} \mid X _ {i}] = 𝟎$ and $𝔼[e _ {i} \mid X _ {i}, Z _ {i}] = 0$, the leading linear nuisance cross-terms $n^{-1/2}\sum _ {i=1}^{n} I _ {i}\widetilde{Z} _ {i}(m(X _ {i}) - \widehat{m} _ {i})$ and $n^{-1/2}\sum _ {i=1}^{n} I _ {i}(g _ {Z}(X _ {i}) - \widehat{g} _ {i})e _ {i}$ have conditional mean zero and vanish in probability, while the product bias-variance remainder $n^{-1/2}\sum _ {i=1}^{n} I _ {i}(g _ {Z}(X _ {i}) - \widehat{g} _ {i})(m(X _ {i}) - \widehat{m} _ {i}) - n^{-1/2}\sum _ {i=1}^{n} I _ {i}(Z _ {i} - \widehat{g} _ {i})\widehat{e} _ {i}$ is $O _ {p}(\sqrt{n}(h^{2\nu} + (n h^{d})^{-1})b _ {n}^{-2})$ for a $\nu$-th order kernel and $C^{\nu}$ functions $m, g _ {Z}$ ($C^{\nu-1}$ bounded $f _ {X}$). For a nonnegative second-order kernel ($\nu = 2$) and isotropic Step-1 bandwidth $h$, negligibility $o _ {p}(1)$ requires both $n b _ {n}^{-4}h^{8} \to 0$ ($\sqrt{n}h^{4} \to 0$, controlling squared bias) and $n h^{2d}b _ {n}^{4} \to \infty$ ($\sqrt{n}(nh^{d})^{-1} \to 0 \iff nh^{2d} \to \infty$, controlling diagonal/variance terms); the window $n^{-1/(2d)} \ll h \ll n^{-1/8}$ is nonempty if and only if $2d \lt 8 \iff d \in \lbrace1, 2, 3\rbrace$ (and indeed contains the AIMSE rate $h \asymp n^{-1/(4+d)}$ since $\frac{4}{4+d} \gt \frac{1}{2}$ for $d \le 3$, whereas $d \ge 4$ requires higher-order kernels of order $\nu \gt d/2$ or cross-fitting), yielding $\sqrt{n}(\widehat{\beta} - \beta) = \boldsymbol{\Phi}^{-1}n^{-1/2}\sum _ {i=1}^{n}\widetilde{Z} _ {i}e _ {i} + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, \boldsymbol{\Phi}^{-1}\boldsymbol{\Psi}\boldsymbol{\Phi}^{-1})$ (note Step 2 must use heteroskedasticity-robust White standard errors unless $𝔼[e^{2} \mid X, Z] = \sigma^{2}$ is constant). (2) *Step 3 oracle equivalence*: For any linear smoother $\widehat{m}(x) = \sum _ {i=1}^{n} w _ {ni}(x)(Y _ {i} - Z _ {i}^{\prime}\widehat{\beta})$ with Step-3 bandwidth $\widetilde{h}$ ($\widetilde{h} _ {j} \to 0$, $n\vert\widetilde{h}\vert \to \infty$) and $\widehat{m} _ {\mathrm{oracle}}(x) := \sum _ {i=1}^{n} w _ {ni}(x)(m(X _ {i}) + e _ {i})$, we have $\widehat{m}(x) - \widehat{m} _ {\mathrm{oracle}}(x) = -\bigl(\sum _ {i=1}^{n} w _ {ni}(x)Z _ {i}\bigr)^{\prime}(\widehat{\beta} - \beta)$; since $\sum _ {i=1}^{n} w _ {ni}(x)Z _ {i} \xrightarrow{p} g _ {Z}(x) = O _ {p}(1)$ (by `Theorem 19.8` / `Proposition 19.1`) and $\widehat{\beta} - \beta = O _ {p}(n^{-1/2})$, multiplying by $\sqrt{n\vert\widetilde{h}\vert}$ gives $\sqrt{n\vert\widetilde{h}\vert}(\widehat{m}(x) - \widehat{m} _ {\mathrm{oracle}}(x)) = O _ {p}(\vert\widetilde{h}\vert^{1/2}) = o _ {p}(1)$, so $\widehat{m}(x)$ and its confidence intervals (19.20) share the exact first-order asymptotic distribution of `Proposition 19.1`.

**Note.** Motivated immediately before the three-step algorithm by taking the conditional expectation of (19.26) given $X$ and differencing out $m(X)$. For asymptotic distribution proofs of $\widehat{\beta}$ and $\widehat{m}(x)$, the section refers to Robinson (1988) and Andrews (2004). No 2004 work by Andrews on semiparametric estimation is known, and none is in the book's bibliography, so the printed year is most likely a misprint for 1994. Two 1994 works by Andrews fit the description. His Handbook of Econometrics chapter on empirical process methods in econometrics (vol. 4, 2247-2294) is in the bibliography and treats semiparametric estimators that use a preliminary nonparametric estimate. His Econometrica paper on semiparametric estimators via stochastic equicontinuity (vol. 62, 43-72) applies such a framework to partially parametric regression. The commentary following the procedure notes that first-step nonparametric estimation does not affect the $\sqrt{n}$ asymptotic distribution of $\widehat{\beta}$ when the first-step rate is $o _ p(n^{-1/4})$ (requiring $d \lt 4$ under $h \sim n^{-1/(4+d)}$ in Theorem 19.11), and that the faster $O _ p(n^{-1/2})$ error in $\widehat{\beta}$ does not affect the first-order nonparametric limit of $\widehat{m}(x)$ in step 3. Section 19.24 Partially Linear Regression. Source passage: Ch_19/Ch_19.md, lines 934-938; proof lines 920-932; manuscript p. 698-699.

**Note (references).** (1) Chernozhukov, Victor, Denis Chetverikov, Mert Demirer, Esther Duflo, Christian B. Hansen, Whitney Newey, and James Robins (2018): “Double/debiased machine learning for treatment and structural parameters,” *The Econometrics Journal*, 21, C1-C68. · [DOI 10.1111/ectj.12097](https://doi.org/10.1111/ectj.12097) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)

---

[Previous part](part_05.md) · End of [`ch19`](../ch19.md)
