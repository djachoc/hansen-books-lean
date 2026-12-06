[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.33 Hausman-Taylor model and 2SLS estimator)

**Depends on:** Definition (17.8 within transformation and demeaning operators)

**Statement.**
Hausman and Taylor (1981) consider a generalization of the previous model. Their model is

$$
    Y _ {i t}=X _ {1 i t}^{\prime} \beta _ {1}+X _ {2 i t}^{\prime} \beta _ {2}+Z _ {1 i}^{\prime} \gamma _ {1}+Z _ {2 i}^{\prime} \gamma _ {2}+u _ {i}+\varepsilon _ {i t}
$$

where $X _ {1 i t}$ and $X _ {2 i t}$ are time-varying and $Z _ {1 i}$ and $Z _ {2 i}$ are time-invariant. Let the dimensions of $X _ {1 i t}$, $X _ {2 i t}, Z _ {1 i}$, and $Z _ {2 i}$ be $k _ {1}, k _ {2}, \ell _ {1}$, and $\ell _ {2}$, respectively.

Write the model in matrix notation as

$$
    𝒀=𝑿 _ {1} \beta _ {1}+𝑿 _ {2} \beta _ {2}+𝒁 _ {1} \gamma _ {1}+𝒁 _ {2} \gamma _ {2}+𝒖+\boldsymbol{\varepsilon} . \qquad (17.80)
$$

Let $\overline{𝑿} _ {1}$ and $\overline{𝑿} _ {2}$ denote conformable matrices of individual-specific means and let $\dot{𝑿} _ {1}=𝑿 _ {1}-\overline{𝑿} _ {1}$ and $\dot{𝑿} _ {2}=𝑿 _ {2}-\overline{𝑿} _ {2}$ denote the within-transformed variables.

The Hausman-Taylor model assumes that all regressors are uncorrelated with the idiosyncratic error $\varepsilon _ {i t}$ at all time horizons and that $X _ {1 i t}$ and $Z _ {1 i}$ are exogenous with respect to the fixed effect $u _ {i}$ so that

$$
    \begin{aligned}
    𝔼\left[X _ {1 i t} u _ {i}\right] & =0 \cr
    𝔼\left[Z _ {1 i} u _ {i}\right] & =0 .
    \end{aligned}
$$

The regressors $X _ {2 i t}$ and $Z _ {2 i}$, however, are allowed to be correlated with $u _ {i}$.

Set $𝑿=\left(𝑿 _ {1}, 𝑿 _ {2}, 𝒁 _ {1}, 𝒁 _ {2}\right)$ and $\beta=\left(\beta _ {1}, \beta _ {2}, \gamma _ {1}, \gamma _ {2}\right)$. The assumptions imply the following population moment conditions

$$
    \begin{aligned}
    & 𝔼\left[\dot{𝑿} _ {1}^{\prime}(𝒀-𝑿 \beta)\right]=0 \cr
    & 𝔼\left[\dot{𝑿} _ {2}^{\prime}(𝒀-𝑿 \beta)\right]=0 \cr
    & 𝔼\left[\overline{𝑿} _ {1}^{\prime}(𝒀-𝑿 \beta)\right]=0 \cr
    & 𝔼\left[𝒁 _ {1}^{\prime}(𝒀-𝑿 \beta)\right]=0 .
    \end{aligned}
$$

There are $2 k _ {1}+k _ {2}+\ell _ {1}$ moment conditions and $k _ {1}+k _ {2}+\ell _ {1}+\ell _ {2}$ coefficients. Identification requires $k _ {1} \geq \ell _ {2}$ : that there are at least as many exogenous time-varying regressors as endogenous time-invariant regressors. (This includes the model of the previous section where $k _ {1}=\ell _ {2}=0$.)

Given the moment conditions the coefficients $\beta=\left(\beta _ {1}, \beta _ {2}, \gamma _ {1}, \gamma _ {2}\right)$ can be estimated by 2SLS regression of (17.80) using the instruments $𝒁=\left(\dot{𝑿} _ {1}, \dot{𝑿} _ {2}, \overline{𝑿} _ {1}, 𝒁 _ {1}\right)$ or equivalently $𝒁=\left(𝑿 _ {1}, \dot{𝑿} _ {2}, \overline{𝑿} _ {1}, 𝒁 _ {1}\right)$. This is 2SLS regression treating $𝑿 _ {1}$ and $𝒁 _ {1}$ as exogenous and $𝑿 _ {2}$ and $𝒁 _ {2}$ as endogenous using the excluded instruments $\dot{𝑿} _ {2}$ and $\overline{𝑿} _ {1}$.

**Note (addendum).** Mathematical completion: (1) *Equivalence of the two instrument sets*: For each individual $i$, $𝑿 _ {1i} = \dot{𝑿} _ {1i} + \overline{𝑿} _ {1i}$, so the linear transformation $[\dot{𝑿} _ {1}, \dot{𝑿} _ {2}, \overline{𝑿} _ {1}, 𝒁 _ {1}] \mapsto [\dot{𝑿} _ {1} + \overline{𝑿} _ {1}, \dot{𝑿} _ {2}, \overline{𝑿} _ {1}, 𝒁 _ {1}] = [𝑿 _ {1}, \dot{𝑿} _ {2}, \overline{𝑿} _ {1}, 𝒁 _ {1}]$ is represented by an invertible $(2k _ {1} + k _ {2} + \ell _ {1}) \times (2k _ {1} + k _ {2} + \ell _ {1})$ upper-triangular block matrix of determinant ${1}$; because 2SLS depends on the instrument matrix $𝒁 _ {\mathrm{HT}}$ solely through its column-space orthogonal projector $𝑷 _ {𝒁 _ {\mathrm{HT}}}$, both instrument lists produce **numerically identical** 2SLS estimators! (2) *Exact rank conditions for identification (Hausman and Taylor (1981, Proposition 2.2))*: Beyond the necessary order condition $k _ {1} \ge \ell _ {2}$ (there must be at least as many time-varying $u _ {i}$-exogenous regressors $X _ {1i t}$—whose individual means $\bar{X} _ {1i}$ provide *internal* between-unit instruments after $\dot{X} _ {1it}$ identifies $\beta _ {1}$!—as time-invariant $u _ {i}$-endogenous regressors $Z _ {2i}$), unique population identification of $(\beta _ {1}, \beta _ {2}, \gamma _ {1}, \gamma _ {2})$ under $𝔼[X _ {1is}\varepsilon _ {it}] = 𝟎$, $𝔼[X _ {2is}\varepsilon _ {it}] = 𝟎$, $𝔼[Z _ {1i}\varepsilon _ {it}] = 𝟎$, $𝔼[Z _ {2i}\varepsilon _ {it}] = 𝟎$ ($\forall s, t$) and $𝔼[X _ {1i t}u _ {i}] = 𝟎, 𝔼[Z _ {1i}u _ {i}] = 𝟎$ (on balanced panels, or weighted by $T _ {i}$ on unbalanced panels) holds **if** (sufficient; the necessary and sufficient condition is full column rank of the stacked within/between moment Jacobian) (i) $𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}] \gt 𝟎$ for $\dot{𝑿} _ {i} = [\dot{𝑿} _ {1i}, \dot{𝑿} _ {2i}]$ (identifying $(\beta _ {1}, \beta _ {2})$ from within variation) and (ii) $\mathop{\mathrm{rank}}\nolimits(𝔼[T _ {i}(\bar{X} _ {1i}^{\prime}, Z _ {1i}^{\prime})^{\prime}(Z _ {1i}^{\prime}, Z _ {2i}^{\prime})]) = \ell _ {1} + \ell _ {2}$ with $𝔼[T _ {i}(\bar{X} _ {1i}^{\prime}, Z _ {1i}^{\prime})^{\prime}(\bar{X} _ {1i}^{\prime}, Z _ {1i}^{\prime})] \gt 𝟎$ (equivalently, after projecting $Z _ {2i}$ onto $Z _ {1i}$, $\bar{X} _ {1i}$ has partial rank $\ell _ {2}$ for $Z _ {2i}$).

**Note.** Section 17.33 Hausman-Taylor Model. Source passage: Ch_17/Ch_17.md, lines 1653-1693; manuscript p. 636-637.

**Note (references).** (1) Hausman, Jerry A. and William E. Taylor (1981): “Panel data and unobservable individual effects,” *Econometrica*, 49, 1377-1398. · [DOI 10.2307/1911406](https://doi.org/10.2307/1911406)
