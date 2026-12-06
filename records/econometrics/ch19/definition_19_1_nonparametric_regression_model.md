[Econometrics: records](../README.md) / [`ch19`](README.md)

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
