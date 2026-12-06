[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.20 high-dimensional treatment model and auxiliary reduced forms)

**Depends on:** none

**Statement.**
Consider the linear model

$$
    \begin{aligned}
    Y & =D \theta+X^{\prime} \beta+e  \qquad (29.22)\cr
    𝔼[e \mid D, X] & =0
    \end{aligned}
$$

where $Y$ and $D$ are scalar and $X$ is $p \times 1$. The variable $D$ is the main focus of the regression; the variable $X$ are controls. The goal is inference on $\theta$.

Belloni, Chernozhukov, and Hansen (2014b) deduce that improved coverage accuracy can be achieved if the variable $X$ is included in the regression (29.22) whenever $X$ and $D$ are correlated. This gives rise to the practical suggestion to perform what they call **double-selection**. We start by specifying an auxiliary equation for $D$ :

$$
    \begin{aligned}
    D & =X^{\prime} \gamma+V  \qquad (29.23)\cr
    𝔼[V \mid X] & =0 .
    \end{aligned}
$$

Substituting (29.23) into (29.22) we obtain a reduced form for $Y$ :

$$
    \begin{aligned}
    Y & =X^{\prime} \eta+U  \qquad (29.24)\cr
    𝔼[U \mid X] & =0
    \end{aligned}
$$

where $\eta=\beta+\gamma \theta$ and $U=e+V \theta$. The proposed double-selection algorithm applies model selection (e.g., Lasso selection) separately to equations (29.23) and (29.24), takes the union of the selected regressors, and then estimates (29.22) by least squares using the selected regressors. This method ensures that a variable $X$ is included if it is relevant for the regression (29.22) or if it is correlated with $D$.

**Note (addendum).** Mathematical completion: Assuming $𝔼[\vert Y\vert + \vert D\vert + \Vert X\Vert _ {2}] \lt \infty$, the conditional-mean reduced form $𝔼[U \mid X] = 0$ in (29.24) follows from (29.22)–(29.23) via the tower property $𝔼[e \mid X] = 𝔼[𝔼[e \mid D, X] \mid X] = 0$ a.s., giving $𝔼[U \mid X] = 𝔼[e \mid X] + \theta 𝔼[V \mid X] = 0$ a.s. (and if (29.23) holds only as a linear projection $𝔼[X V] = 0$, then (29.24) holds as a linear projection $𝔼[X U] = 0$). To see explicitly why naive single-equation Post-Lasso on (29.22) (penalizing $\beta$ only) fails uniform $\sqrt{n}$-inference (Leeb and Pötscher (2005); Belloni, Chernozhukov, and Hansen (2014b, Section 2.1)): consider orthonormal $n^{-1}𝑿^{\prime}𝑿 = 𝑰 _ {p}$ and a confounder $X _ {1}$ with strong treatment correlation $\gamma _ {1} \ne 0$ ($\vert\gamma _ {1}\vert \asymp 1$) and local-to-zero outcome effect $\beta _ {1} = c _ {1}/\sqrt{n}$ ($0 \lt \vert c _ {1}\vert \ll \sqrt{\log p}$), with $\beta _ {j} = \gamma _ {j} = 0$ for $j \ge 2$. Under $\lambda \asymp \sqrt{n\log p}$, single-equation Lasso of $Y$ on $(D, X)$ sets $\widehat{\beta} _ {1} = 0$ w.p.a. 1 because $\vert\beta _ {1}\vert = \vert c _ {1}\vert/\sqrt{n} \ll \sqrt{(\log p)/n}$, so naive Post-Lasso regresses $Y$ on $D$ alone and yields $\sqrt{n}(\widehat{\theta} _ {\mathrm{naive}} - \theta) = (n^{-1}𝑫^{\prime}𝑫)^{-1}\bigl(n^{-1/2}𝑫^{\prime}𝒆 + c _ {1}(n^{-1}𝑫^{\prime}𝑿 _ {1})\bigr) \xrightarrow{d} \mathrm{N}\bigl(\frac{\gamma _ {1}c _ {1}}{\gamma _ {1}^{2} + 𝔼[V^{2}]},\thinspace \frac{𝔼[D^{2}e^{2}]}{(\gamma _ {1}^{2} + 𝔼[V^{2}])^{2}}\bigr)$—a non-vanishing $O(1)$ omitted-variable bias! Double selection eliminates this bias because Step 1 regresses $D$ on $X$, where $\vert\gamma _ {1}\vert \asymp 1 \gg \sqrt{(\log p)/n}$ selects $X _ {1}$ w.p.a. 1.

**Note.** Section 29.20 Double Selection Lasso. Source passage: Ch_29/Ch_29.md, lines 773-782, 786-804; manuscript p. 946.

**Note (references).** (1) Belloni, Alexandre, Victor Chernozhukov, and Christian B. Hansen (2014b): “Inference on treatment effects after selection among high-dimensional controls,” *Review of Economic Studies*, 81, 608-650. · [DOI 10.1093/restud/rdt044](https://doi.org/10.1093/restud/rdt044) (2) Leeb, Hannes and Benedikt M. Pötscher (2005): “Model selection and inference: Facts and fiction,” *Econometric Theory*, 21, 21-59. · [DOI 10.1017/s0266466605050036](https://doi.org/10.1017/s0266466605050036)
