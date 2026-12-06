[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.21 selection indicators and unbalanced within operator)

**Depends on:** Definition (17.2 balanced and unbalanced panel data), Definition (17.8 within transformation and demeaning operators), Definition (17.9 fixed effects estimator)

**Statement.**
Think of an unbalanced panel as a shortened version of an idealized balanced panel where the shortening is due to "missing" observations due to random selection. Thus suppose that the underlying (potentially latent) variables are $𝒀 _ {i}=\left(Y _ {i 1}, \ldots, Y _ {i T}\right)^{\prime}$ and $𝑿 _ {i}=\left(X _ {i 1}, \ldots, X _ {i T}\right)^{\prime}$. Let $𝒔 _ {i}=\left(s _ {i 1}, \ldots, s _ {i T}\right)^{\prime}$ be a vector of selection indicators, meaning that $s _ {i t}=1$ if the time period $t$ is observed for individual $i$ and $s _ {i t}=0$ otherwise. Then we can describe the estimators algebraically as follows.

Let $𝑺 _ {i}=\mathop{\mathrm{diag}}\nolimits\left(𝒔 _ {i}\right)$ and $𝑴 _ {i}=𝑺 _ {i}-𝒔 _ {i}\left(𝒔 _ {i}^{\prime} 𝒔 _ {i}\right)^{-1} 𝒔 _ {i}^{\prime}$, which is idempotent. The within transformations can be written as $\dot{𝒀} _ {i}=𝑴 _ {i} 𝒀 _ {i}$ and $\dot{𝑿} _ {i}=𝑴 _ {i} 𝑿 _ {i}$. They have the property that if $s _ {i t}=0$ (so that time period $t$ is missing) then the $t^{\text {th }}$ element of $\dot{𝒀} _ {i}$ and the $t^{\text {th }}$ row of $\dot{𝑿} _ {i}$ are all zeros. The missing observations have been replaced by zeros. Consequently, they do not appear in matrix products and sums.

The fixed effects estimator of $\beta$ based on the observed sample is

$$
    \widehat{\beta} _ {\mathrm{fe}}=\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝒀} _ {i}\right) .
$$

Centered and normalized,

$$
    \sqrt{N}\left(\widehat{\beta} _ {\mathrm{fe}}-\beta\right)=\left(\frac{1}{N} \sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1}\left(\frac{1}{\sqrt{N}} \sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}\right) .
$$

Notationally this appears to be identical to the case of a balanced panel but the difference is that the within operator $𝑴 _ {i}$ incorporates the sample selection induced by the unbalanced panel structure.

**Note (addendum).** Mathematical completion: Well-posedness of $𝑴 _ {i} = 𝑺 _ {i} - 𝒔 _ {i}(𝒔 _ {i}^{\prime}𝒔 _ {i})^{-1}𝒔 _ {i}^{\prime}$ on $ℝ^{T}$ requires $T _ {i} := 𝒔 _ {i}^{\prime}𝒔 _ {i} = \sum _ {t=1}^{T} s _ {it} \ge 1$ (if $T _ {i} = 0$, one sets $𝑴 _ {i} := 𝟎$ via the Moore–Penrose pseudoinverse $(0)^{+} = 0$; if $T _ {i} = 1$, $𝑴 _ {i} = 𝑺 _ {i} - 𝑺 _ {i} = 𝟎$). Because $s _ {it} \in \lbrace0, 1\rbrace$ satisfies $s _ {i t}^{2} = s _ {i t}$, the diagonal matrix $𝑺 _ {i} = \mathop{\mathrm{diag}}\nolimits(𝒔 _ {i})$ satisfies $𝑺 _ {i}^{\prime} = 𝑺 _ {i}$, $𝑺 _ {i}^{2} = 𝑺 _ {i}$, and $𝑺 _ {i}𝒔 _ {i} = 𝒔 _ {i}$, whence direct multiplication verifies symmetry $𝑴 _ {i}^{\prime} = 𝑴 _ {i}$, idempotence $𝑴 _ {i}^{2} = 𝑺 _ {i}^{2} - T _ {i}^{-1}𝑺 _ {i}𝒔 _ {i}𝒔 _ {i}^{\prime} - T _ {i}^{-1}𝒔 _ {i}𝒔 _ {i}^{\prime}𝑺 _ {i} + T _ {i}^{-2}𝒔 _ {i}(𝒔 _ {i}^{\prime}𝒔 _ {i})𝒔 _ {i}^{\prime} = 𝑺 _ {i} - T _ {i}^{-1}𝒔 _ {i}𝒔 _ {i}^{\prime} = 𝑴 _ {i}$, individual-effect annihilation $𝑴 _ {i}𝟏 _ {T} = 𝒔 _ {i} - 𝒔 _ {i}T _ {i}^{-1}(𝒔 _ {i}^{\prime}𝟏 _ {T}) = 𝟎$ (since $𝒔 _ {i}^{\prime}𝟏 _ {T} = T _ {i}$), missing-row annihilation $𝑴 _ {i} = 𝑺 _ {i}𝑴 _ {i}𝑺 _ {i}$ (so latent unobserved values $(Y _ {i t}, X _ {i t})$ when $s _ {i t} = 0$ multiply ${0}$ and never enter $\dot{𝒀} _ {i}$ or $\dot{𝑿} _ {i}$!), and $\mathop{\mathrm{rank}}\nolimits(𝑴 _ {i}) = \mathop{\mathrm{tr}}\nolimits(𝑴 _ {i}) = \max(T _ {i} - 1, 0)$.

**Note.** Section 17.21 Asymptotic Distribution for Unbalanced Panels. Source passage: Ch_17/Ch_17.md, lines 1112-1128; manuscript p. 624-625.
