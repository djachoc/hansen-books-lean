[Econometrics: records](../README.md) / [`examples_ch13`](README.md)

### Example (13.3 estimators as method of moments)

**Depends on:** Definition (13.3 method of moments estimator)

**Statement.**
We now show how most of the estimators discussed so far in the textbook can be written as method of moments estimators.

**Mean**: Set $g _ {i}(\mu)=Y _ {i}-\mu$. The MME is $\widehat{\mu}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}$.

**Mean and Variance**: Set

$$
    g _ {i}\left(\mu, \sigma^{2}\right)=\binom{Y _ {i}-\mu}{\left(Y _ {i}-\mu\right)^{2}-\sigma^{2}} .
$$

The MME are $\widehat{\mu}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}$ and $\widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-\widehat{\mu}\right)^{2}$.

**OLS**: Set $g _ {i}(\beta)=X _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)$. The MME is $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right)$.

**OLS and Variance**: Set

$$
    g _ {i}\left(\beta, \sigma^{2}\right)=\binom{X _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)}{\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}-\sigma^{2}} .
$$

The MME is $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right)$ and $\widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta}\right)^{2}$.

**Multivariate Least Squares, vector form**: Set $g _ {i}(\beta)=\bar{X} _ {i}^{\prime}\left(Y _ {i}-\bar{X} _ {i} \beta\right)$. The MME is $\widehat{\beta}=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \bar{X} _ {i} Y _ {i}\right)$ which is (11.4).

**Multivariate Least Squares, matrix form**: Set $g _ {i}(𝑩)=\mathop{\mathrm{vec}}\nolimits\left(X _ {i}\left(Y _ {i}^{\prime}-X _ {i}^{\prime} 𝑩\right)\right)$. The MME is $\widehat{𝑩}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}^{\prime}\right)$ which is (11.6).

**Seemingly Unrelated Regression**: Set

$$
    g _ {i}(\beta, \Sigma)=\binom{\bar{X} _ {i} \Sigma^{-1}\left(Y _ {i}-\bar{X} _ {i}^{\prime} \beta\right)}{\mathop{\mathrm{vec}}\nolimits\left(\Sigma-\left(Y _ {i}-\bar{X} _ {i}^{\prime} \beta\right)\left(Y _ {i}-\bar{X} _ {i}^{\prime} \beta\right)^{\prime}\right)} .
$$

The MME is $\widehat{\beta}=\left(\sum _ {i=1}^{n} \bar{X} _ {i} \widehat{\Sigma}^{-1} \bar{X} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \bar{X} _ {i} \widehat{\Sigma}^{-1} Y _ {i}\right)$ and $\widehat{\Sigma}=n^{-1} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{X} _ {i}^{\prime} \widehat{\beta}\right)\left(Y _ {i}-\bar{X} _ {i}^{\prime} \widehat{\beta}\right)^{\prime}$.

**IV**: Set $g _ {i}(\beta)=Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)$. The MME is $\widehat{\beta}=\left(𝒁^{\prime} 𝑿\right)^{-1}\left(𝒁^{\prime} 𝒀\right)$.

**Generated Regressors**: Set

$$
    g _ {i}(\beta, 𝑨)=\binom{𝑨^{\prime} Z _ {i}\left(Y _ {i}-Z _ {i}^{\prime} 𝑨 \beta\right)}{\mathop{\mathrm{vec}}\nolimits\left(Z _ {i}\left(X _ {i}^{\prime}-Z _ {i}^{\prime} 𝑨\right)\right)} .
$$

The MME is $\widehat{𝑨}=\left(\sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} Z _ {i} X _ {i}^{\prime}\right)$ and $\widehat{\beta}=\left(\widehat{𝑨}^{\prime} 𝒁^{\prime} 𝒁 \widehat{𝑨}\right)^{-1}\left(\widehat{𝑨}^{\prime} 𝒁^{\prime} 𝒀\right)$.

**Referenced equations:**

$$
    \widehat{\beta}=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} 𝒀\right)=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} Y _ {i}\right) . \qquad (11.4)
$$

$$
    \widehat{𝑩}=\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}, \cdots, \widehat{\beta} _ {m}\right)=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right) . \qquad (11.6)
$$

**Note (printed slip).** In the vector-form Multivariate Least Squares formula, the second factor prints $\sum _ {i=1}^{n} \bar{X} _ {i} Y _ {i}$ with an untransposed regressor matrix; read $\sum _ {i=1}^{n} \bar{X} _ {i}^{\prime} Y _ {i}$ as in (11.4).

**Note (addendum).** Mathematical completion: Finite-sample well-posedness and exact equation counting across the nine examples require three qualifications: (1) *Invertibility conditions*: OLS and OLS-with-variance require $𝑿^{\prime}𝑿 \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $n \ge k$; note $\widehat{\sigma}^{2} \ge 0$ always, with $\widehat{\sigma}^{2} \gt 0$ when $𝒀 \notin \mathop{\mathrm{col}}\nolimits(𝑿){}$); vector-form Multivariate Least Squares requires $\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\bar{X} _ {i} \gt 0$; matrix-form Multivariate Least Squares ($\mathop{\mathrm{vec}}\nolimits(X _ {i}(Y _ {i}^{\prime} - X _ {i}^{\prime}𝑩)) = (𝑰 _ {m} \otimes X _ {i})\mathop{\mathrm{vec}}\nolimits(Y _ {i}^{\prime} - X _ {i}^{\prime}𝑩)$ giving $m k$ equations in $m k$ entries of $𝑩 \in ℝ^{k \times m}$) requires $\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \gt 0$; IV requires square nonsingular $\det(𝒁^{\prime}𝑿) \ne 0$; and Generated Regressors ($X _ {i}, \beta \in ℝ^{k}$, $Z _ {i} \in ℝ^{\ell}$, $𝑨 \in ℝ^{\ell \times k}$, a triangular system of $k + \ell k$ equations in $k + \ell k$ unknowns) requires $𝒁^{\prime}𝒁 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ so $\widehat{𝑨}^{\prime}𝒁^{\prime}𝒁\widehat{𝑨} = 𝑿^{\prime}𝒁(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}𝑿 \gt 0$ (yielding $\widehat{\beta} = \widehat{\beta} _ {2\mathrm{sls}}$). (2) *SUR symmetry redundancy and transpose switch*: In the SUR display, $\bar{X} _ {i}$ switches transpose convention relative to vector-form Multivariate Least Squares ($k \times m$ in $Y _ {i} - \bar{X} _ {i}^{\prime}\beta$ vs $m \times k$ in $Y _ {i} - \bar{X} _ {i}\beta$ above). Moreover, because $\Sigma \in ℝ^{m \times m}$ and $(Y _ {i} - \bar{X} _ {i}^{\prime}\beta)(Y _ {i} - \bar{X} _ {i}^{\prime}\beta)^{\prime}$ are symmetric, $\Sigma$ has only $m(m + 1)/2$ free parameters while $\mathop{\mathrm{vec}}\nolimits(\Sigma - (Y _ {i} - \bar{X} _ {i}^{\prime}\beta)(Y _ {i} - \bar{X} _ {i}^{\prime}\beta)^{\prime})$ writes $m^{2}$ equations with $m(m - 1)/2$ duplicate off-diagonal pairs; a non-redundant just-identified $\ell = k + m(m + 1)/2$ representation replaces $\mathop{\mathrm{vec}}\nolimits$ by the half-vectorization $\mathop{\mathrm{vech}}\nolimits$. (3) *Coupled nonlinear SUR equations*: Unlike OLS-with-variance or Generated Regressors (which solve recursively in closed form), the SUR equations for $(\widehat{\beta}, \widehat{\Sigma})$ are mutually coupled fixed-point equations (matching the Gaussian SUR score equations / iterated FGLS), requiring $\widehat{\Sigma} \gt 0$ ($n \ge m + k _ {\max}$) at the solution and potentially admitting multiple roots in finite samples.

**Note.** Section 13.3 Method of Moments Estimators. Source passage: Ch_13/Ch_13.md, lines 45-87; manuscript p. 415-416.
