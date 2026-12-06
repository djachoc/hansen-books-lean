[Econometrics: records](../README.md) / [`ch19`](README.md)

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
