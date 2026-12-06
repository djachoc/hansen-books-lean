[Econometrics: records](../README.md) / [`ch23`](README.md)

### Definition (23.1 CES production function regression model)

**Depends on:** Definition (23.1 nonlinear regression model)

**Statement.**
Our second example is a **Constant Elasticity of Substitution (CES)** production function, which was introduced by Arrow, Chenery, Minhas, and Solow (1961) as a generalization of the popular Cobb-Douglass production function. The CES function for two inputs is

$$
    Y=\left\lbrace\begin{array}{cl}
    A\left(\alpha X _ {1}^{\rho}+(1-\alpha) X _ {2}^{\rho}\right)^{\nu / \rho}, & \text { if } \rho \neq 0 \cr
    A\left(X _ {1}^{\alpha} \mkern0mu X _ {2}^{(1-\alpha)}\right)^{\nu}, & \text { if } \rho=0 .
    \end{array}\right.
$$

where $A$ is heterogeneous (random) productivity, $\nu\gt0, \alpha \in(0,1)$, and $\rho \in(-\infty, 1]$. The coefficient $\nu$ is the elasticity of scale. The coefficient $\alpha$ is the share parameter. The coefficient $\rho$ is a re-writing ${ }^{1}$ of the elasticity of substitution $\sigma$ between the inputs and satisfies $\sigma=1 /(1-\rho)$. The elasticity satisfies ${\sigma\gt1}$ if ${\rho\gt0}$, and ${\sigma\lt1}$ if ${\rho\lt0}$. At $\rho=0$ we obtain the unit elastic Cobb-Douglas function. Setting $\rho=1$ and $\nu=1$ we obtain a linear production function. Taking the limit $\rho \rightarrow-\infty$ we obtain the Leontief production function.

Set $\log A=\beta+e$. The framework implies the regression model

$$
    \log Y=\beta+\frac{\nu}{\rho} \log \left(\alpha X _ {1}^{\rho}+(1-\alpha) X _ {2}^{\rho}\right)+e \qquad (23.3)
$$

with parameters $\theta=(\rho, \nu, \alpha, \beta)$.

**Note (addendum).** Mathematical completion: Well-posedness of (23.3) requires $Y \gt 0$, $X _ {1} \gt 0$, $X _ {2} \gt 0$, and $A \gt 0$ $P$-almost surely (with ${\nu \gt 0}$, $\alpha \in (0, 1)$, and $\rho \in (-\infty, 1]$). Both boundary limits follow rigorously for fixed $x _ {1}, x _ {2} \gt 0$: as ${\rho \to 0}$, $\alpha\exp(\rho\log x _ {1}) + (1 - \alpha)\exp(\rho\log x _ {2}) = 1 + \rho[\alpha\log x _ {1} + (1 - \alpha)\log x _ {2}] + O(\rho^{2})$ implies $\lim _ {\rho \to 0}\frac{\nu}{\rho}\log(\alpha x _ {1}^{\rho} + (1 - \alpha)x _ {2}^{\rho}) = \nu[\alpha\log x _ {1} + (1 - \alpha)\log x _ {2}]$, so extending (23.3) by continuity at $\rho = 0$ makes $\rho \mapsto m(x, \theta)$ $C^{\infty}$ across $\rho = 0$ (whereas the literal ratio $\nu/\rho$ in (23.3) has a removable ${0}/0$ singularity at $\rho = 0$, and $\sigma = (1 - \rho)^{-1} \to +\infty$ as ${\rho \uparrow 1}$); as $\rho \to -\infty$, writing $m _ {\ast} := \min(x _ {1}, x _ {2})$ gives $m _ {\ast} \le (\alpha x _ {1}^{\rho} + (1 - \alpha)x _ {2}^{\rho})^{1/\rho} \le \min(\alpha, 1 - \alpha)^{1/\rho}m _ {\ast}$ for ${\rho \lt 0}$, so $(\alpha x _ {1}^{\rho} + (1 - \alpha)x _ {2}^{\rho})^{\nu/\rho} \to \min(x _ {1}, x _ {2})^{\nu}$ (Leontief). Note also that imposing $𝔼[e \mid X _ {1}, X _ {2}] = 0$ in (23.3) specifies the CEF of $\log Y$ rather than $Y$ (since $𝔼[Y \mid X _ {1}, X _ {2}]$ multiplies $e^{\beta}$ by $𝔼[e^{e} \mid X _ {1}, X _ {2}]$), and identifying $(\rho, \alpha)$ requires ${\nu \gt 0}$, $\alpha \in (0, 1)$, and non-constant input ratio $X _ {1}/X _ {2}$ taking at least three distinct values with positive probability.

**Note.** Footnote 1 notes that parameterizing the regression directly in terms of the elasticity of substitution $\sigma$ rather than $\rho$ is unadvised because it makes the regression function more nonlinear and difficult to optimize. Section 23.1 Introduction. Source passage: Ch_23/Ch_23.md, lines 42-59; manuscript p. 772-773.

**Note (references).** (1) Arrow, Kenneth J., Hollis B. Chenery, Bagicha S. Minhas, and Robert M. Solow (1961): “Capital-labor substitution and economic efficiency,” *Review of Economics and Statistics*, 43, 225-250. · [DOI 10.2307/1927286](https://doi.org/10.2307/1927286)
