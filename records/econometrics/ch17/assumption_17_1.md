[Econometrics: records](../README.md) / [`ch17`](README.md)

### Assumption 17.1

**Depends on:** Definition (17.5 one-way error component model)

**Regime.** one-way error component model with conditionally mean-zero, homoskedastic, mutually and serially uncorrelated individual and idiosyncratic errors given X_i

**Statement.**
**Assumption 17.1 Random Effects.** Model (17.4) holds with

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i t} \mid 𝑿 _ {i}\right] & =0  \qquad (17.5)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i t}^{2} \mid 𝑿 _ {i}\right] & =\sigma _ {\varepsilon}^{2}  \qquad (17.6)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i t} \varepsilon _ {j s} \mid 𝑿 _ {i}\right] & =0  \qquad (17.7)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[u _ {i} \mid 𝑿 _ {i}\right] & =0  \qquad (17.8)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[u _ {i}^{2} \mid 𝑿 _ {i}\right] & =\sigma _ {u}^{2}  \qquad (17.9)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[u _ {i} \varepsilon _ {i t} \mid 𝑿 _ {i}\right] & =0 \qquad (17.10)
    \end{aligned}
$$

where (17.7) holds for all $s \neq t$.

**Referenced equations:**

$$
    e _ {i t}=u _ {i}+\varepsilon _ {i t} \qquad (17.4)
$$

**Note (printed slip).** Equation (17.7) prints $𝔼[\varepsilon _ {i t} \varepsilon _ {j s} \mid 𝑿 _ {i}] = 0$ with 'where (17.7) holds for all $s \neq t$'; read $\varepsilon _ {i s}$ for $\varepsilon _ {j s}$ (serial uncorrelation across time periods within individual $i$, as used immediately below in $𝔼[𝒆 _ i 𝒆 _ i' \mid 𝑿 _ i]$).

**Note (addendum).** Mathematical completion: Formalization requires finite second moments $𝔼[\varepsilon _ {it}^{2}] \lt \infty$ and $𝔼[u _ {i}^{2}] \lt \infty$ with $\sigma _ {\varepsilon}^{2} \gt 0$ (strictly positive so $\boldsymbol{\Omega} _ {i}$ is nonsingular) and $\sigma _ {u}^{2} \ge 0$, reading (17.7) as $𝔼[\varepsilon _ {it}\varepsilon _ {is} \mid 𝑿 _ {i}] = 0$ for all $s \ne t$ in $S _ {i}$. For full-sample finite-sample GLS theory (`Result (17.6 conditional unbiasedness and variance of random effects GLS)` and `Result (17.6 Gauss-Markov efficiency of random effects GLS Eq. 17.13)`), conditioning on $𝑿 _ {i}$ in (17.5)–(17.10) must be supplemented by mutual independence across individuals $i = 1, \dots, N$ (or conditioning on the full sample $𝑿 = (𝑿 _ {1}^{\prime}, \dots, 𝑿 _ {N}^{\prime})^{\prime}$ with $𝔼[𝒆 _ {i}𝒆 _ {j}^{\prime} \mid 𝑿] = 𝟎$ for $i \ne j$) so that $𝔼[𝒆 \mid 𝑿] = 𝟎$ and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma _ {\varepsilon}^{2}\mathop{\mathrm{diag}}\nolimits(\boldsymbol{\Omega} _ {1}, \dots, \boldsymbol{\Omega} _ {N})$.

**Note.** Section 17.6 Random Effects. Source passage: Ch_17/Ch_17.md, lines 191-229; manuscript p. 605.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/FiniteMoments.lean#L28-L41)
