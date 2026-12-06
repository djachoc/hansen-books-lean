[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Result (11.5 central moment variance)

**Depends on:** Definition (11.5 central moments and sample analogs), Result (11.4 smooth function inference)

**Regime.** i.i.d. observations with moments through order 2m, evaluated after centering, inherited: Result (11.4 smooth function inference).

**Delivers.** Asymptotic variance and a plug-in standard error for the sample central moment.

**Statement.**
We deduce that the asymptotic variance of $\widehat{\mu} _ {m}$ is

$$
    \begin{aligned}
    V _ {m} & =𝑯^{\prime} 𝑽 _ {\theta} 𝑯 \cr
    & =m^{2} \mu _ {m-1}^{2} \mathop{\mathrm{var}}\nolimits[\tilde{X}]-2 m \mu _ {m-1} \mathop{\mathrm{cov}}\nolimits\left(\widetilde{X}^{m}, \widetilde{X}\right)+\mathop{\mathrm{var}}\nolimits\left[\widetilde{X}^{m}\right] \cr
    & =m^{2} \mu _ {m-1}^{2} \mathop{\mathrm{var}}\nolimits[X]-2 m \mu _ {m-1} \mu _ {m+1}+\mu _ {2 m}-\mu _ {m}^{2}
    \end{aligned}
$$

where we use $\mathop{\mathrm{var}}\nolimits\left[\widetilde{X}^{m}\right]=\mu _ {2 m}-\mu _ {m}^{2}$ and

$$
    \mathop{\mathrm{cov}}\nolimits\left(\widetilde{X}^{m}, \widetilde{X}\right)=𝔼\left[\left((X-𝔼[X])^{m}-\mu _ {m}\right)(X-𝔼[X])\right]=𝔼\left[(X-𝔼[X])^{m+1}\right]=\mu _ {m+1} .
$$

An estimator is

$$
    \widehat{V} _ {m}=m^{2} \widehat{\mu} _ {m-1}^{2} \widehat{\sigma}^{2}-2 m \widehat{\mu} _ {m-1} \widehat{\mu} _ {m+1}+\widehat{\mu} _ {2 m}-\widehat{\mu} _ {m}^{2} .
$$

The standard error for $\widehat{\mu} _ {m}$ is $s\left(\widehat{\mu} _ {m}\right)=\sqrt{n^{-1} \widehat{V} _ {m}}$.

**Proof.**
This estimator falls in the class of smooth function models. Since $\widehat{\mu} _ {m}$ is invariant to $\mu$ we can assume $\mu=0$ for the distribution theory if we center $X$ at $\mu$. Set $\widetilde{X}=X-\mu$,

$$
    Z=\left(\begin{array}{c}
    \widetilde{X} \cr
    \widetilde{X}^{2} \cr
    \vdots \cr
    \widetilde{X}^{m}
    \end{array}\right),
$$

and

$$
    𝑽 _ {\theta}=\left(\begin{array}{cccc}
    \mathop{\mathrm{var}}\nolimits[\widetilde{X}] & \mathop{\mathrm{cov}}\nolimits\left(\widetilde{X}, \widetilde{X}^{2}\right) & \cdots & \mathop{\mathrm{cov}}\nolimits\left(\widetilde{X}, \widetilde{X}^{m}\right) \cr
    \mathop{\mathrm{cov}}\nolimits\left(\widetilde{X}^{2}, \widetilde{X}\right) & \mathop{\mathrm{var}}\nolimits\left[\widetilde{X}^{2}\right] & \cdots & \mathop{\mathrm{cov}}\nolimits\left(X^{2}, \widetilde{X}^{m}\right) \cr
    \vdots & \vdots & \ddots & \vdots \cr
    \mathop{\mathrm{cov}}\nolimits\left(\widetilde{X}^{m}, \widetilde{X}\right) & \mathop{\mathrm{cov}}\nolimits\left(\widetilde{X}^{m}, \widetilde{X}^{2}\right) & \cdots & \mathop{\mathrm{var}}\nolimits\left[\widetilde{X}^{m}\right]
    \end{array}\right) .
$$

Set

$$
    h(u)=\left[(-1)^{m}(1-m) u _ {1}^{m}+\sum _ {k=2}^{m-1}\binom{m}{k}(-1)^{m-k} u _ {k} u _ {1}^{m-k}+u _ {m}\right] .
$$

It has derivative vector

$$
    𝑯(u)=\left(\begin{array}{c}
    (-1)^{m}(1-m) m u _ {1}^{m-1}+\sum _ {k=2}^{m-1}(-1)^{m-k}\binom{m}{k}(m-k) u _ {k} u _ {1}^{m-k-1} \cr
    (-1)^{m-2}\binom{m}{2} u _ {1}^{m-2} \cr
    \vdots \cr
    (-1)\binom{m}{m-1} u _ {1} \cr
    1
    \end{array}\right) .
$$

Evaluated at the moments (and using $\mu=0$ ),

$$
    𝑯=\left(\begin{array}{c}
    -m \mu _ {m-1} \cr
    0 \cr
    \vdots \cr
    0 \cr
    1
    \end{array}\right) .
$$

**Note (printed slip).** In the covariance matrix V_θ of centered powers, the row-2, column-m entry is printed as cov(X², X̃ᵐ); read cov(X̃², X̃ᵐ).

**Note (addendum).** Mathematical completion: Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. scalar random variables with $m \ge 2$ and $𝔼[X^{2m}] \lt \infty$ (hence $𝔼\vert\widetilde{X}\vert^{2m} \le 2^{2m-1}(𝔼\vert X\vert^{2m} + \vert\mu\vert^{2m}) \lt \infty$), and adopt the central-moment convention $\mu _ {1} = 𝔼[X - \mu] = 0$ and $\widehat{\mu} _ {1} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n}) = 0$ (cf. `Definition (2.17 first central moment convention)`) when evaluating $V _ {m}$ and $\widehat{V} _ {m}$ at $m = 2$ (where rows $2, \dots, m-1$ of $𝑯(u)$ are empty and row ${1}$ is $-2u _ {1} = 0$, giving $𝑯 = (0, 1)^{\prime}$, $V _ {2} = \mu _ {4} - \mu _ {2}^{2}$, and $\widehat{V} _ {2} = \widehat{\mu} _ {4} - \widehat{\mu} _ {2}^{2}$). For $m \ge 3$, evaluating $𝑯(u)$ at $u = 𝔼[Z] = (0, \mu _ {2}, \dots, \mu _ {m})^{\prime}$ annihilates $(-1)^{m}(1-m)m u _ {1}^{m-1}$ and every $2 \le k \le m - 2$ summand in row ${1}$ (each carrying a positive power $u _ {1}^{m-k-1}$) as well as rows $2, \dots, m-1$ (carrying $u _ {1}^{m-k}$), leaving only the $k = m - 1$ summand $(-1)^{1}\binom{m}{m-1}(1)\mu _ {m-1} = -m\mu _ {m-1}$ in row ${1}$ and ${1}$ in row $m$. Because $X _ {i} - \bar{X} _ {n} = \widetilde{X} _ {i} - \bar{\widetilde{X}} _ {n}$, $\widehat{\mu} _ {m} = h(\frac{1}{n}\sum _ {i=1}^{n}Z _ {i})$ identically, so `Result (11.4 smooth function inference)` (van der Vaart (1998, Theorem 3.1)) yields $\sqrt{n}(\widehat{\mu} _ {m} - \mu _ {m}) \xrightarrow{d} \mathrm{N}(0, V _ {m})$ with influence-function variance $V _ {m} = \mathop{\mathrm{var}}\nolimits[\widetilde{X}^{m} - m\mu _ {m-1}\widetilde{X}] \ge 0$. Moreover, with $d _ {i} := X _ {i} - \bar{X} _ {n}$ ($\frac{1}{n}\sum _ {i=1}^{n}d _ {i} = 0$), expanding $\frac{1}{n}\sum _ {i=1}^{n}(d _ {i}^{m} - m\widehat{\mu} _ {m-1}d _ {i} - \widehat{\mu} _ {m})^{2}$ gives the exact identity $\widehat{V} _ {m} = \frac{1}{n}\sum _ {i=1}^{n}(d _ {i}^{m} - m\widehat{\mu} _ {m-1}d _ {i} - \widehat{\mu} _ {m})^{2} \ge 0$ when $\widehat{\sigma}^{2} = \widehat{\mu} _ {2}$ (and ${\ge 0}$ a fortiori when $\widehat{\sigma}^{2} = s^{2} = \frac{n}{n-1}\widehat{\mu} _ {2}$ for $n \ge 2$), ensuring $s(\widehat{\mu} _ {m})$ is always real; and for every $1 \le r \le 2m$, $\widehat{\mu} _ {r} = \sum _ {k=0}^{r}\binom{r}{k}(-\bar{\widetilde{X}} _ {n})^{r-k}(\frac{1}{n}\sum _ {i=1}^{n}\widetilde{X} _ {i}^{k}) \xrightarrow{p} \mu _ {r}$ by Theorem 7.4 and Theorem 7.7, proving $\widehat{V} _ {m} \xrightarrow{p} V _ {m}$.

**Note.** The argument preceding the variance formula constructs the covariance matrix of centered powers and evaluates the derivative at the centered distribution. The identities following the variance formula finish its simplification. Section 11.5 Central Moments. Source passage: Ch_11/Ch_11.md, lines 392-414; proof lines 340-390; manuscript p. 231.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L741-L1158)
