[Econometrics: records](../README.md) / [`ch12`](README.md)

### Theorem 12.8

**Depends on:** Assumption 12.2, Theorem 12.2, Procedure (12.23 pairs bootstrap for 2SLS), Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators)

**Regime.** i.i.d. sample with pairs bootstrap resampling; inherited: Assumption 12.2

**Delivers.** conditional bootstrap convergence in distribution sqrt(n)(beta_hat*\_2sls - beta_hat_2sls) ->\_d* N(0, V_beta) and studentized T* ->\_d* N(0, 1)

**Statement.**
**Theorem 12.8** Under Assumption 12.2, as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\beta} _ {2 \mathrm{sls}}^{\ast}-\widehat{\beta} _ {2 \mathrm{sls}}\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}\right)
$$

where $𝑽 _ {\beta}$ is the 2SLS asymptotic variance from Theorem 12.2. Furthermore,

$$
    T^{\ast}=\frac{\sqrt{n}\left(\widehat{\beta} _ {2 \mathrm{sls}}^{\ast}-\widehat{\beta} _ {2 \mathrm{sls}}\right)}{s\left(\widehat{\beta} _ {2 \mathrm{sls}}^{\ast}\right)} \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}(0,1) .
$$

**Proof.**
We now show that the bootstrap estimator has the same asymptotic distribution as the sample estimator. For overidentified cases this demonstration requires a bit of extra care. This was first shown by Hahn (1996).

The sample observations satisfy the model $Y _ {1}=X^{\prime} \beta+e$ with $𝔼[Z e]=0$. The true value of $\beta$ in the population can be written as

$$
    \beta=\left(𝔼\left[X Z^{\prime}\right] 𝔼\left[Z Z^{\prime}\right]^{-1} 𝔼\left[Z X^{\prime}\right]\right)^{-1} 𝔼\left[X Z^{\prime}\right] 𝔼\left[Z Z^{\prime}\right]^{-1} 𝔼\left[Z Y _ {1}\right] .
$$

The true value in the bootstrap universe is obtained by replacing the population moments by the sample moments, which equals the 2SLS estimator

$$
    \begin{aligned}
    & \left(𝔼^{\ast}\left[X^{\ast} Z^{\ast \prime}\right] 𝔼^{\ast}\left[Z^{\ast} Z^{\ast \prime}\right]^{-1} 𝔼^{\ast}\left[Z^{\ast} X^{\ast \prime}\right]\right)^{-1} 𝔼^{\ast}\left[X^{\ast} Z^{\ast \prime}\right] 𝔼^{\ast}\left[Z^{\ast} Z^{\ast \prime}\right]^{-1} 𝔼^{\ast}\left[Z^{\ast} Y _ {1}^{\ast}\right] \cr
    & =\left(\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\left[\frac{1}{n} 𝒁^{\prime} 𝒀 _ {1}\right] \cr
    & =\widehat{\beta} _ {2 \text { sls }} .
    \end{aligned}
$$

The bootstrap observations thus satisfy the equation $Y _ {1 i}^{\ast}=X _ {i}^{\ast \prime} \widehat{\beta} _ {2 \mathrm{sls}}+e _ {i}^{\ast}$. In matrix notation for the sample this is

$$
    𝒀 _ {1}^{\ast}=𝑿^{\ast \prime} \widehat{\beta} _ {2 \mathrm{sls}}+𝒆^{\ast} . \qquad (12.43)
$$

Given a bootstrap triple $\left(Y _ {1 i}^{\ast}, X _ {i}^{\ast}, Z _ {i}^{\ast}\right)=\left(Y _ {1 j}, X _ {j}, Z _ {j}\right)$ for some observation $j$ the true bootstrap error is

$$
    e _ {i}^{\ast}=Y _ {1 j}-X _ {j}^{\prime} \widehat{\beta} _ {2 \mathrm{sls}}=\widehat{e} _ {j} .
$$

It follows that

$$
    𝔼^{\ast}\left[Z^{\ast} e^{\ast}\right]=n^{-1} 𝒁^{\prime} \widehat{𝒆} . \qquad (12.44)
$$

This is generally not equal to zero in the over-identified case.

This an an important complication. In over-identified models the true observations satisfy the population condition $𝔼[Z e]=0$ but in the bootstrap sample $𝔼^{\ast}\left[Z^{\ast} e^{\ast}\right] \neq 0$. This means that to apply the central limit theorem to the bootstrap estimator we first have to recenter the moment condition. That is, (12.44) and the bootstrap CLT imply

$$
    \frac{1}{\sqrt{n}}\left(𝒁^{\ast \prime} 𝒆^{\ast}-𝒁^{\prime} \widehat{𝒆}\right)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\left(Z _ {i}^{\ast} \mkern0mu e _ {i}^{\ast}-𝔼^{\ast}\left[Z^{\ast} e^{\ast}\right]\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Omega) \qquad (12.45)
$$

where

$$
    \Omega=𝔼\left[Z Z^{\prime} e^{2}\right] .
$$

Using (12.43) we can normalize the bootstrap estimator as

$$
    \begin{aligned}
    \sqrt{n}\left(\widehat{\boldsymbol{\beta}} _ {2 \mathrm{sls}}^{\ast}-\widehat{\boldsymbol{\beta}} _ {2 \mathrm{sls}}\right) & =\sqrt{n}\left(𝑿^{\ast \prime} 𝒁^{\ast}\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} 𝒁^{\ast \prime} 𝑿^{\ast}\right)^{-1} 𝑿^{\ast \prime} 𝒁^{\ast}\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} 𝒁^{\ast \prime} 𝒆^{\ast} \cr
    & =\left(\left(\frac{1}{n} 𝑿^{\ast \prime} 𝒁^{\ast}\right)\left(\frac{1}{n} 𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1}\left(\frac{1}{n} 𝒁^{\ast \prime} 𝑿^{\ast}\right)\right)^{-1} \cr
    & \times\left(\frac{1}{n} 𝑿^{\ast \prime} 𝒁^{\ast}\right)\left(\frac{1}{n} 𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} \frac{1}{\sqrt{n}}\left(𝒁^{\ast \prime} 𝒆^{\ast}-𝒁^{\prime} \widehat{𝒆}\right)  \qquad (12.46)\cr
    & +\left(\left(\frac{1}{n} 𝑿^{\ast \prime} 𝒁^{\ast}\right)\left(\frac{1}{n} 𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1}\left(\frac{1}{n} 𝒁^{\ast \prime} 𝑿^{\ast}\right)\right)^{-1}
    \end{aligned}
$$

$$
    \begin{aligned}
    & \times\left(\frac{1}{n} 𝑿^{\ast \prime} 𝒁^{\ast}\right)\left(\frac{1}{n} 𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1}\left(\frac{1}{\sqrt{n}} 𝒁^{\prime} \widehat{𝒆}\right) \qquad (12.47)
    \end{aligned}
$$

Using the bootstrap WLLN,

$$
    \begin{aligned}
    & \frac{1}{n} 𝑿^{\ast \prime} 𝒁^{\ast}=\frac{1}{n} 𝑿^{\prime} 𝒁+o _ {p}(1) \cr
    & \frac{1}{n} 𝒁^{\ast \prime} 𝒁^{\ast}=\frac{1}{n} 𝒁^{\prime} 𝒁+o _ {p}(1) .
    \end{aligned}
$$

This implies (12.47) is equal to

$$
    \sqrt{n}\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑿\right)\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆}+o _ {p}(1)=0+o _ {p}(1) .
$$

The equality holds because the 2SLS first-order condition implies $𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆}=0$. Also, combined with (12.45) we see that (12.46) converges in bootstrap distribution to

$$
    \left(𝑸 _ {X Z} 𝑸 _ {Z Z}^{-1} 𝑸 _ {Z X}\right)^{-1} 𝑸 _ {X Z} 𝑸 _ {Z Z}^{-1} \mathrm{\nobreakspace N}(0, \Omega)=\mathrm{N}\left(0, 𝑽 _ {\beta}\right)
$$

where $𝑽 _ {\beta}$ is the 2SLS asymptotic variance from Theorem 12.2. This is the asymptotic distribution of $\sqrt{n}\left(\widehat{\beta} _ {2 \text { sls }}^{\ast}-\widehat{\beta} _ {2 \text { sls }}\right)$.

By standard calculations we can also show that bootstrap t-ratios are asymptotically normal.

**Note (printed slip).** In the proof, equation (12.43) prints $𝒀 _ 1^\ast = 𝑿^{\ast\prime}\widehat{\beta} _ {2\mathrm{sls}} + 𝒆^\ast$ with an extraneous transpose prime on the $n \times k$ matrix $𝑿^\ast$; read $𝒀 _ 1^\ast = 𝑿^\ast\widehat{\beta} _ {2\mathrm{sls}} + 𝒆^\ast$.

**Note (addendum).** Mathematical completion: In the theorem statement, for vector $\beta \in ℝ^{k}$, read the studentized bootstrap $t$-ratio coordinatewise as $T _ {j}^{\ast} = (\widehat{\beta} _ {2\mathrm{sls},j}^{\ast} - \widehat{\beta} _ {2\mathrm{sls},j})/s(\widehat{\beta} _ {2\mathrm{sls},j}^{\ast}) = \sqrt{n}(\widehat{\beta} _ {2\mathrm{sls},j}^{\ast} - \widehat{\beta} _ {2\mathrm{sls},j})/([\widehat{𝑽} _ {\beta}^{\ast}] _ {jj})^{1/2}$ for each $j = 1, \dots, k$ (noting $s(\widehat{\beta} _ {2\mathrm{sls},j}) := (n^{-1}[\widehat{𝑽} _ {\beta}] _ {jj})^{1/2}$ in `Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators)` already contains $n^{-1/2}$, so writing $\sqrt{n}$ in the numerator of $T^{\ast}$ means $s(\widehat{\beta} _ {2\mathrm{sls},j}^{\ast})$ there denotes $([\widehat{𝑽} _ {\beta}^{\ast}] _ {jj})^{1/2}$!). Formally, $\xrightarrow{d^{\ast}}$ denotes conditional weak convergence in $ℙ$-probability (cf. van der Vaart (1998, Theorem 23.4)), i.e., $\sup _ {t \in ℝ^{k}}\vert ℙ^{\ast}(\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}}^{\ast} - \widehat{\beta} _ {2\mathrm{sls}}) \le t) - \Phi _ {𝑽 _ {\beta}}(t)\vert \xrightarrow{p} 0$, and $o _ {p}(1)$ in the bootstrap WLLN displays denotes $o _ {p^{\ast}}(1)$ in $ℙ$-probability ($ℙ^{\ast}(\Vert\cdot\Vert \gt \varepsilon) \xrightarrow{p} 0$ for all ${\varepsilon \gt 0}$). Complete proof of the three steps skipped in the text (Hahn (1996, Theorem 1)): (1) *Bootstrap WLLN in* $ℙ$*-probability*: Conditional on the sample $ℱ _ {n}$, the resampled rows are i.i.d. uniform over $\lbrace1, \dots, n\rbrace$, so $𝔼^{\ast}[\Vert n^{-1}𝒁^{\ast\prime}𝒁^{\ast} - \widehat{𝑸} _ {ZZ}\Vert _ {F}^{2}] = n^{-2}\sum _ {j=1}^{n}\Vert Z _ {j}Z _ {j}^{\prime} - \widehat{𝑸} _ {ZZ}\Vert _ {F}^{2} \le n^{-1}(n^{-1}\sum _ {j=1}^{n}\Vert Z _ {j}\Vert^{4}) = O _ {p}(n^{-1}) \xrightarrow{p} 0$ under `Assumption 12.2` (`Theorem 6.1`), and similarly $𝔼^{\ast}[\Vert n^{-1}𝑿^{\ast\prime}𝒁^{\ast} - \widehat{𝑸} _ {XZ}\Vert _ {F}^{2}] \le n^{-1}(n^{-1}\sum _ {j=1}^{n}\Vert X _ {j}\Vert^{2}\Vert Z _ {j}\Vert^{2}) = O _ {p}(n^{-1}) \xrightarrow{p} 0$; Markov's inequality (`Result (Markov's Inequality (standard form) B.36)`) yields $n^{-1}𝒁^{\ast\prime}𝒁^{\ast} = \widehat{𝑸} _ {ZZ} + o _ {p^{\ast}}(1) = 𝑸 _ {ZZ} + o _ {p^{\ast}}(1)$ and $n^{-1}𝑿^{\ast\prime}𝒁^{\ast} = \widehat{𝑸} _ {XZ} + o _ {p^{\ast}}(1) = 𝑸 _ {XZ} + o _ {p^{\ast}}(1)$. (2) *Conditional Lindeberg–Feller CLT for (12.45)*: Set $\xi _ {ni}^{\ast} := Z _ {i}^{\ast}e _ {i}^{\ast} - \bar{m} _ {n}$ where $\bar{m} _ {n} := n^{-1}𝒁^{\prime}\widehat{𝒆} = 𝔼^{\ast}[Z _ {i}^{\ast}e _ {i}^{\ast}] = n^{-1}𝒁^{\prime}𝒆 - \widehat{𝑸} _ {ZX}(\widehat{\beta} _ {2\mathrm{sls}} - \beta) = O _ {p}(n^{-1/2}) = o _ {p}(1)$. Then $\mathop{\mathrm{Var}}\nolimits^{\ast}(\xi _ {ni}^{\ast}) = \widehat{\Omega} - \bar{m} _ {n}\bar{m} _ {n}^{\prime} \xrightarrow{p} \Omega$ by `Theorem 12.3`. For the Lindeberg condition (`hansen_2022_probabilitystatistics :: Theorem 9.3`, applied conditionally on the sample), fix ${\varepsilon \gt 0}$: using $\Vert Z _ {j}\widehat{e} _ {j}\Vert \le \Vert Z _ {j}e _ {j}\Vert + \Vert Z _ {j}\Vert\Vert X _ {j}\Vert\Vert\widehat{\beta} _ {2\mathrm{sls}} - \beta\Vert$, we bound $ℙ(\max _ {1 \le j \le n}\Vert Z _ {j}\Vert\Vert X _ {j}\Vert \gt \eta n^{1/2}) \le \sum _ {j=1}^{n}ℙ(\Vert Z _ {j}\Vert^{2}\Vert X _ {j}\Vert^{2} \gt \eta^{2}n) = nℙ(\Vert Z _ {1}\Vert^{2}\Vert X _ {1}\Vert^{2} \gt \eta^{2}n) \le \eta^{-2}𝔼[\Vert Z _ {1}\Vert^{2}\Vert X _ {1}\Vert^{2}\mathbb{1}\lbrace\Vert Z _ {1}\Vert^{2}\Vert X _ {1}\Vert^{2} \gt \eta^{2}n\rbrace] \to 0$ for every ${\eta \gt 0}$ because $𝔼[\Vert Z _ {1}\Vert^{2}\Vert X _ {1}\Vert^{2}] \le (𝔼\Vert Z _ {1}\Vert^{4})^{1/2}(𝔼\Vert X _ {1}\Vert^{4})^{1/2} \lt \infty$! Since $\Vert\widehat{\beta} _ {2\mathrm{sls}} - \beta\Vert = O _ {p}(n^{-1/2})$ and $\Vert\bar{m} _ {n}\Vert = o _ {p}(1)$, $\max _ {1 \le j \le n}\Vert Z _ {j}\widehat{e} _ {j} - Z _ {j}e _ {j} - \bar{m} _ {n}\Vert/\sqrt{n} \xrightarrow{p} 0$, reducing $𝔼^{\ast}[\Vert\xi _ {n1}^{\ast}\Vert^{2}\mathbb{1}\lbrace\Vert\xi _ {n1}^{\ast}\Vert \gt \varepsilon\sqrt{n}\rbrace]$ to $O _ {p}(1)\cdot n^{-1}\sum _ {j=1}^{n}\Vert Z _ {j}e _ {j}\Vert^{2}\mathbb{1}\lbrace\Vert Z _ {j}e _ {j}\Vert \gt (\varepsilon/3)\sqrt{n}\rbrace + o _ {p}(1) \xrightarrow{p} 0$ by dominated convergence and Khinchin's WLLN since $𝔼\Vert Z _ {1}e _ {1}\Vert^{2} \lt \infty$! (3) *Cancellation of (12.47) and studentization*: Writing $\widehat{𝑮} _ {n}^{\ast} := (n^{-1}𝑿^{\ast\prime}𝑷 _ {𝒁^{\ast}}𝑿^{\ast})^{-1}(n^{-1}𝑿^{\ast\prime}𝒁^{\ast})(n^{-1}𝒁^{\ast\prime}𝒁^{\ast})^{-1}$ and $\widehat{𝑮} _ {n} := (n^{-1}𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}(n^{-1}𝑿^{\prime}𝒁)(n^{-1}𝒁^{\prime}𝒁)^{-1}$, notice $n^{-1/2}𝒁^{\prime}\widehat{𝒆} = O _ {p}(1)$, so (12.47) equals $\widehat{𝑮} _ {n}(n^{-1/2}𝒁^{\prime}\widehat{𝒆}) + (\widehat{𝑮} _ {n}^{\ast} - \widehat{𝑮} _ {n})(n^{-1/2}𝒁^{\prime}\widehat{𝒆}) = 0 + o _ {p^{\ast}}(1)\cdot O _ {p}(1) = o _ {p^{\ast}}(1)$ because $𝑿^{\prime}𝑷 _ {𝒁}\widehat{𝒆} = 0$ identically! Finally, expanding $\widehat{e} _ {i}^{\ast} = e _ {i}^{\ast} - X _ {i}^{\ast\prime}(\widehat{\beta} _ {2\mathrm{sls}}^{\ast} - \widehat{\beta} _ {2\mathrm{sls}})$ exactly as in `Theorem 12.3` gives $\widehat{\Omega}^{\ast} = n^{-1}\sum _ {i=1}^{n}Z _ {i}^{\ast}Z _ {i}^{\ast\prime}e _ {i}^{\ast2} + o _ {p^{\ast}}(1) = \widehat{\Omega} + o _ {p^{\ast}}(1) \xrightarrow{p^{\ast}} \Omega$, so $\widehat{𝑽} _ {\beta}^{\ast} \xrightarrow{p^{\ast}} 𝑽 _ {\beta} \gt 0$ and $T _ {j}^{\ast} \xrightarrow{d^{\ast}} \mathrm{N}(0, 1)$ by conditional Slutsky.

**Note.** The Hahn (1996) derivation recentering the overidentified bootstrap moment condition and expanding $\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}}^\ast - \widehat{\beta} _ {2\mathrm{sls}})$ precedes the theorem box in Section 12.23. Section 12.23 Bootstrap for 2SLS. Source passage: Ch_12/Ch_12.md, lines 1462-1472; proof lines 1370-1460; manuscript p. 362.

**Note (references).** (1) Hahn, Jinyong (1996): “A note on bootstrapping generalized method of moments estimators,” *Econometric Theory*, 12, 187-197. · [DOI 10.1017/s0266466600006496](https://doi.org/10.1017/s0266466600006496) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L13262-L13329)
