[Econometrics: records](../README.md) / [`ch27`](README.md)

### Definition (27.10 Heckman sample selection model)

**Depends on:** none

**Statement.**
Suppose that the observations $\left\lbrace Y _ {i}, X _ {i}, Z _ {i}\right\rbrace$ are a random sample where $Y$ is a selected variable (such as wage, which is only observed if a person has wage income). Heckman's approach is to build a joint model of the full sample (not just the selected sample) and use this to estimate the model parameters.

Heckman's model is

$$
    \begin{aligned}
    Y^{\ast} & =X^{\prime} \beta+e \cr
    S^{\ast} & =Z^{\prime} \gamma+u \cr
    S & =\mathbb{1}\left\lbrace S^{\ast}\gt0\right\rbrace \cr
    Y & =\left\lbrace\begin{array}{cl}
    Y^{\ast} & \text { if } S=1 \cr
    \text { missing } & \text { if } S=0
    \end{array}\right.
    \end{aligned}
$$

with

$$
    \binom{e}{u} \sim \mathrm{\nobreakspace N}\left(0,\left(\begin{array}{cc}
    \sigma^{2} & \sigma _ {21} \cr
    \sigma _ {21} & 1
    \end{array}\right)\right) .
$$

The model specifies that the latent variables $Y^{\ast}$ and $S^{\ast}$ are linear in regressors $X$ and $Z$ with structural errors $e$ and $u$. The variable $S$ indicates *selection* and follows a probit equation. The variable $Y$ equals the latent variable $Y^{\ast}$ if selected $(S=1)$ and otherwise is missing. The model specifies that the errors are jointly normal with covariance $\sigma _ {21}$. The variance of $u$ is not identified so is normalized to equal 1.

**Note (addendum).** Mathematical completion: Three structural premises omitted from the displayed equations are required for downstream identification and estimation: (1) *Conditional joint normality*: the error law holds conditionally on all regressors, $(e, u)' \mid (X, Z) \sim \mathrm{N}(0, \Sigma _ {eu})$ (equivalently $(e, u) \perp (X, Z){}$), justifying conditioning on $(X, Z, S = 1)$ in (27.7) and in the joint likelihood. (2) *Covariance positive definiteness*:

$$
    \Sigma _ {eu} = \begin{pmatrix} \sigma^{2} & \sigma _ {21} \cr \sigma _ {21} & 1 \end{pmatrix} \ge 0
$$

requires $\sigma^{2} \ge \sigma _ {21}^{2}$, and nondegeneracy of the bivariate normal density in `Definition (27.10 Heckman maximum likelihood estimator)` requires $\det(\Sigma _ {eu}) = \sigma^{2} - \sigma _ {21}^{2} \gt 0$, i.e., ${\sigma \gt 0}$ and ${\vert\rho\vert \lt 1}$ where $\rho := \sigma _ {21}/\sigma \in (-1, 1)$ is the structural error correlation ($\sigma _ {21} = \rho\sigma$). (3) *Scale normalization and data representation*: if $S^{\ast} = Z'\tilde{\gamma} + \tilde{u}$ with $\mathop{\mathrm{var}}\nolimits(\tilde{u}) = \sigma _ {u}^{2} \gt 0$ and $\mathop{\mathrm{cov}}\nolimits(e, \tilde{u}) = \tilde{\sigma} _ {21}$, then $\mathbb{1}\lbrace S^{\ast} \gt 0\rbrace = \mathbb{1}\lbrace Z'(\tilde{\gamma}/\sigma _ {u}) + \tilde{u}/\sigma _ {u} \gt 0\rbrace$, making $(\beta, \tilde{\gamma}, \sigma^{2}, \tilde{\sigma} _ {21}, \sigma _ {u}^{2})$ observationally equivalent to $(\beta, \tilde{\gamma}/\sigma _ {u}, \sigma^{2}, \tilde{\sigma} _ {21}/\sigma _ {u}, 1)$ (`Result (25.4 scale non-identification and identified parameters)`); formally, each i.i.d. draw is $(S _ {i}, S _ {i}Y _ {i}^{\ast}, X _ {i}, Z _ {i})$ (or $Y _ {i} \in \mathrm{Option}\thinspace ℝ$), with $(S _ {i}, X _ {i}, Z _ {i})$ observed for all $i = 1, \dots, n$.

**Note.** Section 27.10 Heckman's Model. Source passage: Ch_27/Ch_27.md, lines 384-409; manuscript p. 863-864.
