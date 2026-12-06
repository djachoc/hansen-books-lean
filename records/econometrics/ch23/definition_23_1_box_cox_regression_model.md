[Econometrics: records](../README.md) / [`ch23`](README.md)

### Definition (23.1 Box-Cox regression model)

**Depends on:** Definition (23.1 nonlinear regression model)

**Statement.**
Our first example is the **Box-Cox regression model**. The Box-Cox transformation (Box and Cox, 1964) for a strictly positive variable $x\gt0$ is

$$
    x^{(\lambda)}= \begin{cases}\frac{x^{\lambda}-1}{\lambda}, & \text { if } \lambda \neq 0 \cr \log (x), & \text { if } \lambda=0 .\end{cases} \qquad (23.1)
$$

The Box-Cox transformation continuously nests linear $(\lambda=1)$ and logarithmic $(\lambda=0)$ functions. Figure 23.1(a) displays the Box-Cox transformation (23.1) over $x \in(0,2]$ for $\lambda=2,1,0,0.5,0$, and -1. The parameter $\lambda$ controls the curvature of the function.

The Box-Cox regression model is

$$
    Y=\beta _ {0}+\beta _ {1} X^{(\lambda)}+e
$$

which has parameters $\theta=\left(\beta _ {0}, \beta _ {1}, \lambda\right)$. The regression function is linear in $\left(\beta _ {0}, \beta _ {1}\right)$ but nonlinear in $\lambda$.

**Note (addendum).** Mathematical completion: Requires $X \gt 0$ $P$-almost surely so $X^{\lambda} = \exp(\lambda\log X)$ and $\log X$ are real and finite for all $\lambda \in ℝ$. Expanding $\exp(\lambda\log x) = \sum _ {m=0}^{\infty}\frac{(\lambda\log x)^{m}}{m!}$ yields the power-series representation $x^{(\lambda)} = \sum _ {m=1}^{\infty}\frac{\lambda^{m-1}(\log x)^{m}}{m!}$ for every $(x, \lambda) \in (0, \infty) \times ℝ$, proving that $(x, \lambda) \mapsto x^{(\lambda)}$ is $C^{\infty}$ on $(0, \infty) \times ℝ$ with $\lim _ {\lambda \to 0}\frac{x^{\lambda} - 1}{\lambda} = \log x$, $\frac{\partial}{\partial x}x^{(\lambda)} = x^{\lambda - 1} \gt 0$, and $\frac{\partial^{2}}{\partial x^{2}}x^{(\lambda)} = (\lambda - 1)x^{\lambda - 2}$ (strictly concave in $x$ for ${\lambda \lt 1}$, affine at $\lambda = 1$ since $x^{(1)} = x - 1$, and strictly convex for ${\lambda \gt 1}$). Point identification of $\theta = (\beta _ {0}, \beta _ {1}, \lambda)$ fails in two important cases: if $\beta _ {1} = 0$, $m(x, \beta _ {0}, 0, \lambda) = \beta _ {0}$ does not depend on $\lambda$ so $\lambda$ is unidentified (Davies (1977)); and even if $\beta _ {1} \ne 0$, if $\mathop{\mathrm{supp}}\nolimits(X) = \lbrace x _ {1}, x _ {2}\rbrace$ has at most two positive points, then for every $\lambda \in ℝ$ the linear system $\beta _ {0} + \beta _ {1}x _ {j}^{(\lambda)} = \mu _ {j}$ ($j = 1, 2$) has a unique solution $(\beta _ {0}(\lambda), \beta _ {1}(\lambda))$ since $x _ {1} \ne x _ {2} \implies x _ {1}^{(\lambda)} \ne x _ {2}^{(\lambda)}$, so identification requires $\beta _ {1} \ne 0$ and at least three distinct positive support points of $X$ (Newey and McFadden (1994, Section 2.2)).

**Note.** Section 23.1 Introduction. Source passage: Ch_23/Ch_23.md, lines 20-34; manuscript p. 772.

**Note (references).** (1) Box, George E. P. and Dennis R. Cox, (1964): “An analysis of transformations,” *Journal of the Royal Statistical Society, Series B*, 26, 211-252. · [DOI 10.1111/j.2517-6161.1964.tb00553.x](https://doi.org/10.1111/j.2517-6161.1964.tb00553.x) (2) Davies, Robert B. (1977): “Hypothesis testing when a nuisance parameter is present only under the alternative,” *Biometrika*, 64, 247-254. · [DOI 10.2307/2335690](https://doi.org/10.2307/2335690) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
