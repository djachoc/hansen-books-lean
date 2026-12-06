[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.5 impulse response function)

**Depends on:** Definition (15.3 multivariate linear projection and innovations)

**Statement.**
One of the most important concepts in applied multivariate time series is the **impulse response function (IRF)** which is defined as the change in $Y _ {t}$ due to a change in an innovation or shock. In this section we define the baseline IRF - the unnormalized non-orthogonalized impulse response function - which is the change in $Y _ {t}$ due to a change in an innovation $e _ {t}$. Specifically, we define the impulse response of variable $i$ with respect to innovation $j$ as the change in the time $t$ projection of the $i^{t h}$ variable $Y _ {i t+h}$ due to the $j^{t h}$ innovation $e _ {j t}$

$$
    \mathop{\mathrm{IRF}}\nolimits _ {i j}(h)=\frac{\partial}{\partial e _ {j t}} 𝒫 _ {t}\left[Y _ {i t+h}\right] .
$$

There are $m^{2}$ such responses for each horizon $h$. We can write them as an $m \times m$ matrix

$$
    \mathop{\mathrm{IRF}}\nolimits(h)=\frac{\partial}{\partial e _ {t}^{\prime}} 𝒫 _ {t}\left[Y _ {t+h}\right] .
$$

**Note (addendum).** Mathematical completion: To give $\mathop{\mathrm{IRF}}\nolimits(h) = \frac{\partial}{\partial e _ t^{\prime}}𝒫 _ t[Y _ {t+h}]$ a rigorous non-heuristic meaning on $L^2(\Omega, ℱ, ℙ; ℝ^m)$, assume $Y _ t$ is covariance stationary with nonsingular innovation covariance $\Sigma = 𝔼[e _ t e _ t^{\prime}] \gt 0$ (`Theorem 15.1`). Because $ℳ _ t = ℳ _ {t-1} \oplus \mathop{\mathrm{span}}\nolimits\lbrace e _ {1t}, \dots, e _ {mt}\rbrace$ is an orthogonal direct sum (Brockwell and Davis (1991, Corollary 5.7.1)), the projection update from $t - 1$ to $t$ is an exact linear function of $e _ t$: $𝒫 _ t[Y _ {t+h}] - 𝒫 _ {t-1}[Y _ {t+h}] = \boldsymbol{\Lambda} _ h e _ t$ $ℙ$-a.s., where $\boldsymbol{\Lambda} _ h := 𝔼[(𝒫 _ t[Y _ {t+h}] - 𝒫 _ {t-1}[Y _ {t+h}])e _ t^{\prime}]\Sigma^{-1} = 𝔼[Y _ {t+h}e _ t^{\prime}]\Sigma^{-1} \in ℝ^{m \times m}$ is uniquely identified if and only if ${\Sigma \gt 0}$ (if $\Sigma$ is singular, linear representations in $e _ t$ are indeterminate on $\ker(\Sigma){}$), and $\frac{\partial}{\partial e _ t^{\prime}}𝒫 _ t[Y _ {t+h}]$ denotes the Fréchet Jacobian $\boldsymbol{\Lambda} _ h$ of $e \mapsto 𝒫 _ {t-1}[Y _ {t+h}] + \boldsymbol{\Lambda} _ h e$. Moreover, this linear-projection IRF coincides with the nonlinear conditional-expectation IRF $\delta \mapsto 𝔼[Y _ {t+h} \mid e _ t = \delta, ℱ _ {t-1}] - 𝔼[Y _ {t+h} \mid ℱ _ {t-1}] = \Theta _ h \delta$ when $Y _ t = \mu + \sum _ {\ell=0}^{\infty} \Theta _ {\ell}e _ {t-\ell}$ with $(e _ t, ℱ _ t)$ satisfying $𝔼[e _ {t+k} \mid ℱ _ t] = 0$ for $1 \le k \le h$, whereas mere white-noise uncorrelatedness does not imply conditional-mean linearity (Pesaran and Shin (1998, Section 2)).

**Note.** Defining the impulse response via conditional expectation coincides with the linear projection definition when $e _ t$ is a martingale difference sequence; in a linear VAR the response is symmetric in innovation sign and linear in innovation magnitude. Section 15.5 Impulse Response. Source passage: Ch_15/Ch_15.md, lines 164-174; manuscript p. 515.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4) (2) Pesaran, H. H. and Shin, Y. (1998). "Generalized impulse response analysis in linear multivariate models." Economics Letters 58(1), 17–29. · [DOI 10.1016/S0165-1765(97)00214-0](https://doi.org/10.1016/S0165-1765(97)00214-0)
