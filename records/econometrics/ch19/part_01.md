[Econometrics: records](../README.md) / [`ch19`](../ch19.md) / part 1 of 6

### Definition (19.1 nonparametric regression model)

**Depends on:** none

**Statement.**
To get started, suppose that there is a single real-valued regressor $X$. We consider the case of vector-valued regressors later. The nonparametric regression model is

$$
    \begin{aligned}
    Y & =m(X)+e \cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e^{2} \mid X\right] & =\sigma^{2}(X) .
    \end{aligned}
$$

We assume that we have $n$ observations for the pair $(Y, X)$. The goal is to estimate $m(x)$ either at a single point $x$ or at a set of points. For most of our theory we focus on estimation at a single point $x$ which is in the interior of the support of $X$.

In addition to the conventional regression assumptions we assume that both $m(x)$ and $f(x)$ (the marginal density of $X$ ) are continuous in $x$. For our theoretical treatment we assume that the observations are i.i.d. The methods extend to dependent observations but the theory is more advanced. See Fan and Yao (2003). We discuss clustered observations in Section 19.20.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$, well-posedness of the conditional expectation $m(X) = 𝔼[Y \mid X]$ requires $𝔼\vert Y\vert \lt \infty$ (`Integrable Y`), under which $e := Y - m(X)$ satisfies $𝔼[e \mid X] = 0$ $ℙ$-a.s., and well-posedness of a finite conditional variance $\sigma^{2}(X) = 𝔼[e^{2} \mid X] \lt \infty$ $ℙ$-a.s. holds whenever $𝔼[e^{2}] \lt \infty$ (with $𝔼[Y^{2}] \lt \infty$ equivalent to $𝔼[m(X)^{2}] \lt \infty$ and $𝔼[\sigma^{2}(X)] \lt \infty$ by $𝔼[Y^{2}] = 𝔼[m(X)^{2}] + 𝔼[\sigma^{2}(X)]$). Because conditional expectations are defined only up to $P _ {X}$-null sets, evaluating $m(x)$ and $\sigma^{2}(x)$ at a single point $x \in ℝ$ requires selecting canonical continuous versions on an open neighborhood $𝒩$ of $x$ where the Lebesgue density $f(x)$ of $X$ is strictly positive (uniquely pinning down $m(x)$ and $\sigma^{2}(x)$ at $x$). Note also that requiring $f$ to be continuous on all of $ℝ$ would exclude compactly supported densities with boundary jumps such as $X \sim U[0, 10]$ in Section 19.10; throughout the chapter, continuity of $m$ and $f$ is needed only on the interior of $\mathop{\mathrm{supp}}\nolimits(X)$ (or one-sidedly at boundary points in `Theorem 19.5` and `Theorem 19.6`).

**Note.** Section 19.1 Introduction. Source passage: Ch_19/Ch_19.md, lines 17-29; manuscript p. 671.

**Note (references).** (1) Fan, Jianqing and Qiwei Yao (2003): *Nonlinear Time Series: Nonparametric and Parametric Methods*, Springer-Verlag. · [DOI 10.1007/978-0-387-69395-8](https://doi.org/10.1007/978-0-387-69395-8)

---

### Definition (19.2 binned means estimator)

**Depends on:** Definition (19.1 nonparametric regression model)

**Statement.**
For clarity, fix the point $x$ and consider estimation of $m(x)$. This is the expectation of $Y$ for random pairs $(Y, X)$ such that $X=x$. If the distribution of $X$ were discrete then we could estimate $m(x)$ by taking the average of the sub-sample of observations $Y _ {i}$ for which $X _ {i}=x$. But when $X$ is continuous then the probability is zero that $X$ exactly equals $x$. So there is no sub-sample of observations with $X=x$ and this estimation idea is infeasible. However, if $m(x)$ is continuous then it should be possible to get a good approximation by taking the average of the observations for which $X _ {i}$ is *close* to $x$, perhaps for the observations for which $\left\vert X _ {i}-x\right\vert \leq h$ for some small $h\gt0$. As for the case of density estimation we call $h$ a **bandwidth**. This **binned means estimator** can be written as

$$
    \widehat{m}(x)=\frac{\sum _ {i=1}^{n} \mathbb{1}\left\lbrace\left\vert X _ {i}-x\right\vert \leq h\right\rbrace Y _ {i}}{\sum _ {i=1}^{n} \mathbb{1}\left\lbrace\left\vert X _ {i}-x\right\vert \leq h\right\rbrace} . \qquad (19.1)
$$

This is an step function estimator of the regression function $m(x)$.

**Note (addendum).** Mathematical completion: Well-posedness requires $n \ge 1$ and bandwidth $h \gt 0$. Because the denominator $N _ {n}(x, h) := \sum _ {i=1}^{n} \mathbb{1}\lbrace\vert X _ {i} - x\vert \le h\rbrace$ is random, $\widehat{m}(x)$ in (19.1) involves ${0}/0$ on the empty-bin event $\lbrace N _ {n}(x, h) = 0\rbrace$: whenever $p _ {h}(x) := ℙ(\vert X - x\vert \le h) \lt 1$, this event has strictly positive finite-sample probability $ℙ(N _ {n}(x, h) = 0) = (1 - p _ {h}(x))^{n} \gt 0$, so formalizing $\widehat{m}(x)$ as a total measurable random variable requires a deterministic convention (such as $\widehat{m}(x) := 0$) when $N _ {n}(x, h) = 0$. Under `Assumption 19.1` ($f$ continuous near $x$ with $f(x) \gt 0$, $h \to 0$, and $nh \to \infty$), $p _ {h}(x) = 2h f(x) + o(h)$, so $ℙ(N _ {n}(x, h) = 0) \le \exp(-n p _ {h}(x)) = \exp(-2nh f(x)(1 + o(1))) \to 0$ exponentially fast and $\widehat{m}(x)$ is well-defined with probability approaching ${1}$. Note also that (19.1) uses weak inequality $\vert X _ {i} - x\vert \le h$, whereas the normalized Rectangular kernel in Table 19.1 uses strict inequality $\vert u\vert \lt \sqrt{3}$; when $X$ has a Lebesgue density $f$, $ℙ(\vert X _ {i} - x\vert = h) = 0$, so the two conventions agree almost surely at any fixed $x$.

**Note.** Section 19.2 Binned Means Estimator. Source passage: Ch_19/Ch_19.md, lines 33-39; manuscript p. 671-672.

---

### Definition 19.1

**Depends on:** none

**Statement.**
**Definition 19.1** A (second-order) **kernel function** $K(u)$ satisfies

1. $0 \leq K(u) \leq \bar{K}\lt\infty$,
2. $K(u)=K(-u)$,
3. $\int _ {-\infty}^{\infty} K(u) d u=1$,
4. $\int _ {-\infty}^{\infty}\vert u\vert^{r} K(u) d u\lt\infty$ for all positive integers $r$.

**Note (addendum).** Mathematical completion: Implicitly $K : ℝ \to ℝ$ is assumed Borel measurable (cf. `hansen_2022_probabilitystatistics :: Definition 17.1`). Items 1 and 3 imply $K \in L^{p}(ℝ)$ for every $p \in [1, \infty]$ since $\int _ {-\infty}^{\infty} K(u)^{p}\thinspace du \le \bar{K}^{p-1}\int _ {-\infty}^{\infty} K(u)\thinspace du = \bar{K}^{p-1} \lt \infty$; in particular, the roughness $R _ {K} = \int _ {-\infty}^{\infty} K(u)^{2}\thinspace du$ satisfies $0 \lt R _ {K} \le \bar{K} \lt \infty$ ($R _ {K} \gt 0$ since $\int _ {-\infty}^{\infty} K(u)\thinspace du = 1$). Items 1, 3, and 4 imply $0 \lt \kappa _ {2}(K) := \int _ {-\infty}^{\infty} u^{2}K(u)\thinspace du \lt \infty$ (as $u^{2}K(u) = 0$ a.e. would force $K = 0$ a.e.), while symmetry (item 2) together with item 4 guarantees that all odd integer moments exist in $L^{1}(ℝ)$ and vanish: $\int _ {-\infty}^{\infty} u^{2m-1}K(u)\thinspace du = 0$ for every integer $m \ge 1$ (specifically $m = 1, 2$ in (19.32)). By contrast, higher-order bias-reducing kernels of even order ${\nu \ge 4}$ (used in semiparametric regression when regressor dimension $d \ge 4$; Robinson (1988, Section 3)) require $\int _ {-\infty}^{\infty} u^{j}K(u)\thinspace du = 0$ for $1 \le j \le \nu - 1$, which at $j = 2$ forces $K$ to take strictly negative values on a set of positive Lebesgue measure (violating item 1).

**Note.** The commentary immediately following Definition 19.1 explains that a kernel function is essentially a bounded probability density function symmetric about zero, and remarks (printing "Assumption 19.1.4" where Definition 19.1.4 is meant) that finiteness of all absolute moments is a convenient simplification satisfied by all standard kernels. Section 19.3 Kernel Regression. Source passage: Ch_19/Ch_19.md, lines 55-60; manuscript p. 673.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)

---

### Definition 19.2

**Depends on:** Definition 19.1

**Statement.**
**Definition 19.2** A **normalized kernel function** satisfies $\int _ {-\infty}^{\infty} u^{2} K(u) d u=1$.

**Note (addendum).** Mathematical completion: Because every kernel $K _ {0}$ satisfying `Definition 19.1` has strictly positive finite variance $\kappa _ {2}(K _ {0}) := \int _ {-\infty}^{\infty} u^{2}K _ {0}(u)\thinspace du \in (0, \infty)$, there is a unique positive scale transformation $K(u) = \kappa _ {2}(K _ {0})^{1/2} K _ {0}(\kappa _ {2}(K _ {0})^{1/2} u)$ producing a normalized kernel satisfying both `Definition 19.1` and `Definition 19.2` (cf. `hansen_2022_probabilitystatistics :: Definition 17.2`), and using $(K _ {0}, h _ {0})$ in (19.2) or local polynomial regression is algebraically identical to using $(K, h)$ with rescaled bandwidth $h = \kappa _ {2}(K _ {0})^{1/2}h _ {0}$. If an unnormalized kernel $K _ {0}$ with $\kappa _ {2}(K _ {0}) \ne 1$ is used directly at bandwidth $h$, the leading bias functions in `Theorem 19.1` and `Proposition 19.1` acquire the multiplicative factor $\kappa _ {2}(K _ {0})$ (i.e., $B _ {\mathrm{nw}}(x) = \kappa _ {2}(K _ {0})(\frac{1}{2}m''(x) + f(x)^{-1}f'(x)m'(x))$ and $B _ {\mathrm{LL}}(x) = \frac{1}{2}\kappa _ {2}(K _ {0})m''(x){}$), whereas the leading variance in `Theorem 19.2` retains the identical form $R _ {K _ {0}}\sigma^{2}(x)/(f(x)nh)$ with $R _ {K _ {0}} = \int _ {-\infty}^{\infty} K _ {0}(u)^{2}\thinspace du$.

**Note.** Section 19.3 Kernel Regression. Source passage: Ch_19/Ch_19.md, lines 64-64; manuscript p. 673.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (19.3 common normalized second-order kernels)

**Depends on:** Definition 19.1, Definition 19.2

**Statement.**
There are a large number of functions which satisfy Definition 19.1, and many are programmed as options in statistical packages. We list the most important in Table 19.1 below: the **Rectangular**, **Gaussian**, **Epanechnikov**, **Triangular**, and **Biweight** kernels. In practice it is unnecessary to consider kernels beyond these five. For nonparametric regression we recommend either the Gaussian or Epanechnikov kernel, and either will give similar results. In Table 19.1 we express the kernels in normalized form.

Table 19.1: Common Normalized Second-Order Kernels
| Kernel | Formula | $R _ {K}$ |
| :--- | :--- | :--- |
| Rectangular | $K(u)=\left\lbrace\substack{\frac{1}{2 \sqrt{3}}\cr 0}\mkern4mu \substack{\text { if }\lvert u \rvert\lt\sqrt{3}\cr \text { otherwise }}\right.$ | $\frac{1}{2 \sqrt{3}}$ |
| Gaussian | $K(u)=\frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{u^{2}}{2}\right)$ | $\frac{1}{2 \sqrt{\pi}}$ |
| Epanechnikov | $K(u)=\left\lbrace\substack{\frac{3}{4 \sqrt{5}}\left(1-\frac{u^{2}}{5}\right)\cr 0}\mkern4mu \substack{\text { if }\lvert u \rvert\lt\sqrt{5}\cr \text { otherwise }}\right.$ | $\frac{3 \sqrt{5}}{25}$ |
| Triangular | $K(u)=\left\lbrace\substack{\frac{1}{\sqrt{6}}\left(1-\frac{\lvert u \rvert}{\sqrt{6}}\right)\cr 0}\mkern4mu \substack{\text { if }\lvert u \rvert\lt\sqrt{6}\cr \text { otherwise }}\right.$ | $\frac{\sqrt{6}}{9}$ |
| Biweight | $K(u)=\left\lbrace\substack{\frac{15}{16 \sqrt{7}}\left(1-\frac{u^{2}}{7}\right)\cr 0}\mkern4mu \substack{\text { if }\lvert u \rvert\lt\sqrt{7}\cr \text { otherwise }}\right.$ | $\frac{5 \sqrt{7}}{49}$ |

**Note (printed slip).** In Table 19.1, the Biweight kernel formula prints $(1 - u^2/7)$ without the outer square; read $K(u) = \frac{15}{16\sqrt{7}}(1 - u^2/7)^2$ for $\vert u\vert \lt \sqrt{7}$ so that the kernel integrates to ${1}$, has unit variance, and has roughness $R _ K = 5\sqrt{7}/49$.

**Note (addendum).** Mathematical completion: With the squared-factor repair $K(u) = \frac{15}{16\sqrt{7}}(1 - u^{2}/7)^{2}\mathbb{1}\lbrace\vert u\vert \lt \sqrt{7}\rbrace$ on the Biweight row, the four compactly supported kernels in Table 19.1 are obtained from canonical $[-1, 1]$ kernels $K _ {0}$ via $K(u) = \sigma _ {0}K _ {0}(\sigma _ {0}u)$ using $\sigma _ {0}^{2} = \int _ {-1}^{1} v^{2}K _ {0}(v)\thinspace dv$ equal to ${1}/3$ (Rectangular $\frac{1}{2}\mathbb{1}\lbrace\vert v\vert \lt 1\rbrace$), ${1}/5$ (Epanechnikov $\frac{3}{4}(1 - v^{2})\mathbb{1}\lbrace\vert v\vert \lt 1\rbrace$), ${1}/6$ (Triangular $(1 - \vert v\vert)\mathbb{1}\lbrace\vert v\vert \lt 1\rbrace$), and ${1}/7$ (Biweight $\frac{15}{16}(1 - v^{2})^{2}\mathbb{1}\lbrace\vert v\vert \lt 1\rbrace$), while the Gaussian kernel is $\phi(u) = (2\pi)^{-1/2}e^{-u^{2}/2}$ ($\sigma _ {0}^{2} = 1$; cf. `hansen_2022_probabilitystatistics :: Definition (17.3 common normalized kernels)`). Their regularity classes govern the smoothness of $\widehat{m} _ {\mathrm{nw}}(x)$ and $\widehat{m} _ {\mathrm{LL}}(x)$ in $x$: Rectangular is piecewise constant with jumps at $\pm\sqrt{3}$; Epanechnikov and Triangular are Lipschitz ($C^{0,1}(ℝ){}$) with derivative jumps at $\lbrace\pm\sqrt{5}\rbrace$ and $\lbrace0, \pm\sqrt{6}\rbrace$; Biweight is $C^{1,1}(ℝ)$ with second-derivative jumps at $\pm\sqrt{7}$; and Gaussian is $C^{\infty}(ℝ)$ and strictly positive everywhere.

**Note.** The third column of Table 19.1 reports the kernel roughness $R _ K = \int _ {-\infty}^{\infty} K(u)^2 du$, defined formally in Theorem 19.2. Chapter 17 of *Probability and Statistics for Economists* provides further discussion of kernel functions. Section 19.3 Kernel Regression. Source passage: Ch_19/Ch_19.md, lines 66-66, 82-89; manuscript p. 673-674.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (19.3 Nadaraya-Watson estimator)

**Depends on:** Definition (19.1 nonparametric regression model), Definition (19.2 binned means estimator), Definition 19.1

**Statement.**
A generalization of (19.1) is obtained by replacing the indicator function with a kernel function:

$$
    \widehat{m} _ {\mathrm{nw}}(x)=\frac{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) Y _ {i}}{\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)} . \qquad (19.2)
$$

The estimator (19.2) is known as the **Nadaraya-Watson** estimator, the **kernel regression** estimator, or the **local constant** estimator, and was introduced independently by Nadaraya (1964) and Watson (1964).

The rolling binned means estimator (19.1) is the Nadarya-Watson estimator with the rectangular kernel. The Nadaraya-Watson estimator (19.2) can be used with any standard kernel and is typically estimated using the Gaussian or Epanechnikov kernel. In general we recommend the Gaussian kernel because it produces an estimator $\widehat{m} _ {\mathrm{nw}}(x)$ which possesses derivatives of all orders.

The bandwidth $h$ plays a similar role in kernel regression as in kernel density estimation. Namely, larger values of $h$ will result in estimates $\widehat{m} _ {\mathrm{nw}}(x)$ which are smoother in $x$, and smaller values of $h$ will result in estimates which are more erratic. It might be helpful to consider the two extreme cases $h \rightarrow 0$ and $h \rightarrow \infty$. As $h \rightarrow 0$ we can see that $\widehat{m} _ {\mathrm{nw}}\left(X _ {i}\right) \rightarrow Y _ {i}$ (if the values of $X _ {i}$ are unique), so that $\widehat{m} _ {\mathrm{nw}}(x)$ is simply the scatter of $Y _ {i}$ on $X _ {i}$. In contrast, as $h \rightarrow \infty$ then $\widehat{m} _ {\mathrm{nw}}(x) \rightarrow \bar{Y}$, the sample mean. For intermediate values of $h, \widehat{m} _ {\mathrm{nw}}(x)$ will smooth between these two extreme cases.

**Referenced equations:**

$$
    \widehat{m}(x)=\frac{\sum _ {i=1}^{n} \mathbb{1}\left\lbrace\left\vert X _ {i}-x\right\vert \leq h\right\rbrace Y _ {i}}{\sum _ {i=1}^{n} \mathbb{1}\left\lbrace\left\vert X _ {i}-x\right\vert \leq h\right\rbrace} . \qquad (19.1)
$$

**Note (addendum).** Mathematical completion: Formula (19.2) requires $h \gt 0$ and is algebraically well-defined at $x$ whenever $D _ {n}(x, h) := \sum _ {i=1}^{n} K((X _ {i} - x)/h) \gt 0$. For the Gaussian kernel ($K(u) \gt 0$ on $ℝ$), $D _ {n}(x, h) \gt 0$ holds deterministically for every sample and every $(x, h) \in ℝ \times (0, \infty)$; for compactly supported kernels, $\lbrace D _ {n}(x, h) = 0\rbrace$ has positive finite-sample probability whenever $ℙ(K((X - x)/h) \gt 0) \lt 1$ and requires a measurable fallback convention (e.g., $\widehat{m} _ {\mathrm{nw}}(x) := 0$). Whenever $D _ {n}(x, h) \gt 0$, $\widehat{m} _ {\mathrm{nw}}(x) = \sum _ {i=1}^{n} w _ {ni}(x)Y _ {i}$ is a convex combination of $Y _ {1}, \dots, Y _ {n}$ ($w _ {ni}(x) \ge 0$, $\sum _ {i=1}^{n} w _ {ni}(x) = 1$, so $\min _ {1 \le i \le n} Y _ {i} \le \widehat{m} _ {\mathrm{nw}}(x) \le \max _ {1 \le i \le n} Y _ {i}$). Furthermore, the two limiting claims in the text require boundary conditions on $K$ at ${0}$ and $\infty$ beyond `Definition 19.1`: (1) $\lim _ {h \downarrow 0} \widehat{m} _ {\mathrm{nw}}(X _ {i}) = Y _ {i}$ for distinct $X _ {1}, \dots, X _ {n}$ requires $K(0) \gt 0$ and $\lim _ {\vert u\vert\to\infty} K(u) = 0$ so $K((X _ {j} - X _ {i})/h) \to K(0)\mathbb{1}\lbrace j = i\rbrace$ (a bimodal `Definition 19.1` kernel with $K(0) = 0$, such as $K(u) = (2\pi)^{-1/2}u^{2}e^{-u^{2}/2}$, gives zero weight to $Y _ {i}$ at $x = X _ {i}$ for every $h \gt 0$ and fails $\widehat{m} _ {\mathrm{nw}}(X _ {i}) \to Y _ {i}$); and (2) $\lim _ {h \to \infty} \widehat{m} _ {\mathrm{nw}}(x) = \bar{Y}$ requires $K$ to be continuous at ${0}$ with $K(0) \gt 0$, so $K((X _ {i} - x)/h) \to K(0) \gt 0$ for all $i = 1, \dots, n$. All five kernels in Table 19.1 satisfy both conditions. The book's text after the kernel table says the binned estimator uses the rectangular kernel "scaled to have a standard deviation of 1/3"; read variance $\frac{1}{3}$ (standard deviation $1/\sqrt{3}$): the rectangular kernel on $[-1, 1]$ has $\kappa _ {2} = \frac{1}{3}$, which is why the normalized bandwidth $h = \kappa _ {2}^{1/2}h _ {0} = 1/\sqrt{3}$ is equivalent to the binned $h _ {0} = 1$.

**Note.** On Figure 19.1(a), the Nadaraya-Watson estimator with a Gaussian kernel and normalized bandwidth $h = 1/\sqrt{3}$ matches the effective standard deviation of the binned estimator with $h = 1$. Section 19.3 Kernel Regression. Source passage: Ch_19/Ch_19.md, lines 70-80; manuscript p. 673-674.

**Note (references).** (1) Nadaraya, Èlizbar A. (1964): “On estimating regression,” *Theory of Probability and Its Applications*, 9, 141-142. · [DOI 10.1137/1109020](https://doi.org/10.1137/1109020) (2) Watson, Geoffrey S. (1964): “Smooth regression analysis,” *Sankya Series A*, 26, 359-372. · [JSTOR: 25049340](https://www.jstor.org/stable/25049340)

---

### Definition (19.4 local linear estimator)

**Depends on:** Definition (19.1 nonparametric regression model), Definition 19.1, Definition (19.3 Nadaraya-Watson estimator)

**Statement.**
The Nadaraya-Watson (NW) estimator is often called a **local constant** estimator as it locally (about $x)$ approximates $m(x)$ as a constant function. One way to see this is to observe that $\widehat{m} _ {\mathrm{nw}}(x)$ solves the minimization problem

$$
    \widehat{m} _ {\mathrm{nw}}(x)=\underset{m}{\mathop{\mathrm{argmin}}\nolimits} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)\left(Y _ {i}-m\right)^{2} .
$$

This is a weighted regression of $Y$ on an intercept only.

This means that the NW estimator is making the local approximation $m(X) \simeq m(x)$ for $X \simeq x$, which means it is making the approximation

$$
    Y=m(X)+e \simeq m(x)+e .
$$

The NW estimator is a local estimator of this approximate model using weighted least squares.

This interpretation suggests that we can construct alternative nonparametric estimators of $m(x)$ by alternative local approximations. Many such local approximations are possible. A popular choice is the **Local Linear (LL)** approximation. Instead of the approximation $m(X) \simeq m(x)$, LL uses the linear approximation $m(X) \simeq m(x)+m^{\prime}(x)(X-x)$. Thus

$$
    Y=m(X)+e \simeq m(x)+m^{\prime}(x)(X-x)+e .
$$

The LL estimator then applies weighted least squares similarly as in NW estimation.

One way to represent the LL estimator is as the solution to the minimization problem

$$
    \left\lbrace\widehat{m} _ {\mathrm{LL}}(x), \widehat{m} _ {\mathrm{LL}}^{\prime}(x)\right\rbrace=\underset{\alpha, \beta}{\mathop{\mathrm{argmin}}\nolimits} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)\left(Y _ {i}-\alpha-\beta\left(X _ {i}-x\right)\right)^{2} .
$$

Another is to write the approximating model as

$$
    Y \simeq Z(X, x)^{\prime} \beta(x)+e
$$

where $\beta(x)=\left(m(x), m^{\prime}(x)\right)^{\prime}$ and

$$
    Z(X, x)=\binom{1}{X-x} .
$$

This is a linear regression with regressor vector $Z _ {i}(x)=Z\left(X _ {i}, x\right)$ and coefficient vector $\beta(x)$. Applying weighted least squares with the kernel weights we obtain the LL estimator

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{LL}}(x) & =\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) Z _ {i}(x) Z _ {i}(x)^{\prime}\right)^{-1} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) Z _ {i}(x) Y _ {i} \cr
    & =\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1} 𝒁^{\prime} 𝑲 𝒀
    \end{aligned}
$$

where $𝑲=\mathop{\mathrm{diag}}\nolimits\left\lbrace K\left(\left(X _ {1}-x\right) / h\right), \ldots, K\left(\left(X _ {n}-x\right) / h\right)\right\rbrace, 𝒁$ is the stacked $Z _ {i}(x)^{\prime}$, and $𝒀$ is the stacked $Y _ {i}$. This expression generalizes the Nadaraya-Watson estimator as the latter is obtained by setting $Z _ {i}(x)=1$ or constraining $\beta=0$. Notice that the matrices $𝒁$ and $𝑲$ depend on $x$ and $h$.

**Note (addendum).** Mathematical completion: Write $S _ {n,r}(x) := \sum _ {i=1}^{n} K((X _ {i} - x)/h)(X _ {i} - x)^{r}$ ($r = 0, 1, 2$) so

$$
    𝒁^{\prime}𝑲𝒁 = \begin{pmatrix} S _ {n,0}(x) & S _ {n,1}(x) \cr S _ {n,1}(x) & S _ {n,2}(x) \end{pmatrix} .
$$

Because $K \ge 0$, Lagrange's identity gives $\det(𝒁^{\prime}𝑲𝒁) = S _ {n,0}(x)S _ {n,2}(x) - S _ {n,1}(x)^{2} = \frac{1}{2}\sum _ {i=1}^{n}\sum _ {j=1}^{n} K\bigl(\frac{X _ {i}-x}{h}\bigr)K\bigl(\frac{X _ {j}-x}{h}\bigr)(X _ {i} - X _ {j})^{2} \ge 0$, proving that $𝒁^{\prime}𝑲𝒁$ is symmetric positive definite (hence invertible, with a unique global minimizer $(\widehat{m} _ {\mathrm{LL}}(x), \widehat{m} _ {\mathrm{LL}}^{\prime}(x))$ of the weighted least-squares objective) if and only if at least two observations $i \ne j$ have distinct regressor values $X _ {i} \ne X _ {j}$ inside the active support $\lbrace v : K((v - x)/h) \gt 0\rbrace$. Whenever $\det(𝒁^{\prime}𝑲𝒁) \gt 0$, ${2 \times 2}$ inversion yields the explicit linear-smoother representation $\widehat{m} _ {\mathrm{LL}}(x) = \sum _ {i=1}^{n} w _ {ni}^{\mathrm{LL}}(x) Y _ {i}$ with weights $w _ {ni}^{\mathrm{LL}}(x) = \frac{K((X _ {i} - x)/h)(S _ {n,2}(x) - (X _ {i} - x)S _ {n,1}(x))}{S _ {n,0}(x)S _ {n,2}(x) - S _ {n,1}(x)^{2}}$, which satisfy the exact finite-sample "conditional second-order kernel" identities $\sum _ {i=1}^{n} w _ {ni}^{\mathrm{LL}}(x) = 1$ and $\sum _ {i=1}^{n} w _ {ni}^{\mathrm{LL}}(x)(X _ {i} - x) = 0$ at every $x$ (Ruppert and Wand (1994, eq. (2.2))), though $w _ {ni}^{\mathrm{LL}}(x)$ can be negative under asymmetric local designs. If $K$ is continuous at ${0}$ with $K(0) \gt 0$ and $\sum _ {i=1}^{n}(X _ {i} - \bar{X})^{2} \gt 0$, then as $h \to \infty$, $K(0)^{-1}𝑲 \to 𝑰 _ {n}$ and $\widehat{\beta} _ {\mathrm{LL}}(x) \to (\widehat{\alpha} _ {\mathrm{OLS}} + \widehat{\beta} _ {\mathrm{OLS}} x,\thinspace \widehat{\beta} _ {\mathrm{OLS}})^{\prime}$.

**Note.** As $h \rightarrow \infty$, $\widehat{m} _ {\mathrm{LL}}(x)$ approaches the full-sample linear OLS fit $\widehat{\alpha} + \widehat{\beta} x$; at any finite $h$, the second component of $\widehat{\beta} _ {\mathrm{LL}}(x)$ simultaneously estimates the slope $m'(x)$. Section 19.4 Local Linear Estimator. Source passage: Ch_19/Ch_19.md, lines 95-146; manuscript p. 674-676.

**Note (references).** (1) Ruppert, D. and M. P. Wand (1994), "Multivariate locally weighted least squares regression," The Annals of Statistics, 22(3), 1346-1370. · [DOI 10.1214/aos/1176325632](https://doi.org/10.1214/aos/1176325632)

---

### Definition (19.5 local polynomial estimator)

**Depends on:** Definition (19.1 nonparametric regression model), Definition 19.1, Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator)

**Statement.**
The NW and LL estimators are both special cases of the **local polynomial estimator**. The idea is to approximate the regression function $m(x)$ by a polynomial of fixed degree $p$, and then estimate locally using kernel weights.

The approximating model is a $p^{t h}$ order Taylor series approximation

$$
    \begin{aligned}
    Y & =m(X)+e \cr
    & \simeq m(x)+m^{\prime}(x)(X-x)+\cdots+m^{(p)}(x) \frac{(X-x)^{p}}{p!}+e \cr
    & =Z(X, x)^{\prime} \beta(x)+e _ {i}
    \end{aligned}
$$

where

$$
    Z(X, x)=\left(\begin{array}{c}
    1 \cr
    X-x \cr
    \vdots \cr
    \frac{(X-x)^{p}}{p!}
    \end{array}\right) \quad \beta(x)=\left(\begin{array}{c}
    m(x) \cr
    m^{\prime}(x) \cr
    \vdots \cr
    m^{(p)}(x)
    \end{array}\right) .
$$

The estimator is

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{LP}}(x) & =\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) Z _ {i}(x) Z _ {i}(x)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} K\left(\frac{Y _ {i}-x}{h}\right) Z _ {i}(x) Y _ {i}\right) \cr
    & =\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1} 𝒁^{\prime} 𝑲 𝒀
    \end{aligned}
$$

where $Z _ {i}(x)=Z\left(X _ {i}, x\right)$ Notice that this expression includes the Nadaraya-Watson and local linear estimators as special cases with $p=0$ and $p=1$, respectively.

**Note (printed slip).** The third line of the Taylor approximation display prints $+ e _ i$ with an observation subscript in an unindexed population equation; read $+ e$.

**Note (printed slip).** The second sum in the explicit formula for $\widehat{\beta} _ {\mathrm{LP}}(x)$ prints $K((Y _ i - x)/h)$ in the kernel weight; read $K((X _ i - x)/h)$.

**Note (addendum).** Mathematical completion: Fix integer degree $p \ge 0$ and bandwidth $h \gt 0$, and repair $K((Y _ {i} - x)/h)$ to $K((X _ {i} - x)/h)$ in the numerator sum. Because $Z _ {i}(x) = 𝑭 _ {p}^{-1}(1, X _ {i} - x, \dots, (X _ {i} - x)^{p})^{\prime}$ with $𝑭 _ {p} := \mathop{\mathrm{diag}}\nolimits(0!, 1!, \dots, p!)$ and $K \ge 0$, for every nonzero $c \in ℝ^{p+1}$, $c^{\prime}(𝒁^{\prime}𝑲𝒁)c = \sum _ {i=1}^{n} K((X _ {i} - x)/h)(P _ {c}(X _ {i} - x))^{2} \ge 0$, where $P _ {c}(t) = \sum _ {r=0}^{p} c _ {r+1} t^{r}/r!$ is a nonzero polynomial of degree at most $p$ and hence has at most $p$ real roots. Consequently, the $(p + 1) \times (p + 1)$ matrix $𝒁^{\prime}𝑲𝒁$ is symmetric positive definite (so $\widehat{\beta} _ {\mathrm{LP}}(x)$ is uniquely defined) if and only if the active window $\lbrace i \in \lbrace1, \dots, n\rbrace : K((X _ {i} - x)/h) \gt 0\rbrace$ contains at least $p + 1$ distinct values of $X _ {i}$. When invertible, the factorial scaling in $Z(X, x)$ ensures that the $(r + 1)$-th coordinate of $\widehat{\beta} _ {\mathrm{LP}}(x)$ directly estimates $m^{(r)}(x)$ ($0 \le r \le p$) without an extra $r!$ multiplier, and for any polynomial $m(v) = \sum _ {r=0}^{p} \beta _ {r}(v - x)^{r}/r!$ of degree at most $p$, $𝒎 = 𝒁\beta$ yields exact finite-sample reproduction $𝔼[\widehat{\beta} _ {\mathrm{LP}}(x) \mid 𝑿] = (𝒁^{\prime}𝑲𝒁)^{-1}𝒁^{\prime}𝑲𝒁\beta = \beta$.

**Note.** Section 19.5 Local Polynomial Estimator. Source passage: Ch_19/Ch_19.md, lines 158-195; manuscript p. 676.

---

### Assumption 19.1

**Depends on:** Definition (19.1 nonparametric regression model), Definition (19.2 binned means estimator)

**Statement.**
**Assumption 19.1**

1. $h \rightarrow 0$.
2. $n h \rightarrow \infty$.
3. $m(x), f(x)$, and $\sigma^{2}(x)$ are continuous in some neighborhood $𝒩$ of $x$.
4. $f(x)\gt0$.

**Note (addendum).** Mathematical completion: Formally, $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. copies of $(Y, X)$ with $𝔼\vert Y\vert \lt \infty$, $𝔼[e \mid X] = 0$, and $\sigma^{2}(v) = 𝔼[e^{2} \mid X = v]$, $X$ admits a Lebesgue density $f$ at least on an open interval $𝒩 \subset ℝ$ containing the fixed evaluation point $x$, and $h = h _ {n} \gt 0$ ($n \ge 1$) is a deterministic bandwidth sequence satisfying $\lim _ {n\to\infty} h _ {n} = 0$ and $\lim _ {n\to\infty} n h _ {n} = +\infty$ (for example $h _ {n} = c n^{-\gamma}$ with $c \gt 0$ and ${0 \lt \gamma \lt 1}$). Items 3 and 4 require $𝒩$ to be an *open* neighborhood of $x$ on which $m$, $f$, and $\sigma^{2}$ are continuous and $f(x) \gt 0$, which forces $x$ to lie in the topological interior of $\mathop{\mathrm{supp}}\nolimits(X)$ (since continuity of $f$ at $x$ with $f(x) \gt 0$ implies $f(v) \ge f(x)/2 \gt 0$ on $(x - \delta _ {0}, x + \delta _ {0}) \subset 𝒩$); when `Theorem 19.5` and `Theorem 19.6` invoke `Assumption 19.1` at a boundary endpoint $\underline{x}$ or $\bar{x}$ of $S = [\underline{x}, \bar{x}]$, item 3 is interpreted on the relative one-sided neighborhood $[\underline{x}, \underline{x} + \delta _ {0})$ or $(\bar{x} - \delta _ {0}, \bar{x}]$.

**Note.** Maintained throughout Chapter 19 for interior evaluation points $x$, where $f(x)$ is the marginal density of $X$ and $\sigma^2(x) = 𝔼[e^2 \mid X = x]$ is the conditional variance of $e = Y - m(X)$. Section 19.6 Asymptotic Bias. Source passage: Ch_19/Ch_19.md, lines 211-216; manuscript p. 677.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/KernelModel.lean#L35-L48)

---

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

---

[Next part](part_02.md)
