[Econometrics: records](../README.md) / [`ch04`](../ch04.md) / part 3 of 6

### Theorem 4.5

**Depends on:** Definition (4.9 generalized linear regression covariance model), Definition 4.1, hansen_2022_probabilitystatistics :: Theorem 10.6

**Regime.** Linear regression with mean-zero errors conditional on the design, positive definite conditional covariance, full column rank, and an unbiased estimator.

**Delivers.** Generalized least squares lower bound on the conditional covariance of any unbiased estimator.

**Statement.**
**Theorem 4.5** Take the linear regression model (4.17)-(4.19). If $\widetilde{\beta}$ is an unbiased estimator of $\beta$ then

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] \geq \sigma^{2}\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} .
$$

**Referenced equations:**

$$
    𝒀=𝑿 \beta+𝒆 . \qquad (4.17)
$$

$$
    \begin{gathered}
    𝔼[𝒆 \mid 𝑿]=0  \qquad (4.18)
    \end{gathered}
$$

$$
    \begin{gathered}
    \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿]=\Sigma \sigma^{2} \qquad (4.19)
    \end{gathered}
$$

**Proof.**
**Proof of Theorems 4.4 and 4.5** Theorem 4.4 is a special case so we focus on Theorem 4.5. This argument is taken from B. E. Hansen (2021).

Our approach is to calculate the Cramér-Rao bound for a carefully crafted parametric model. This is based on an insight of Newey (1990, Appendix B) for the simpler context of a population expectation.

Without loss of generality, assume that the true coefficient equals $\beta _ {0}=0$ and that $\sigma^{2}=1$. These are merely normalizations which simplify the notation. Also assume that $𝒀$ has a joint density $f(𝒚)$. This assumption can be avoided through use of the Radon-Nikodym derivative.

Define the truncation function $ℝ^{n} \rightarrow ℝ^{n}$

$$
    \psi _ {c}(𝒚)=𝒚 \mathbb{1}\left\lbrace\left\vert 𝑿^{\prime} \Sigma^{-1} 𝒚\right\vert \leq c\right\rbrace-𝔼\left[𝒀 \mathbb{1}\left\lbrace\left\vert 𝑿^{\prime} \Sigma^{-1} 𝒀\right\vert \leq c\right\rbrace\right] .
$$

Notice that it satisfies $\left\vert\psi _ {c}(𝒚)\right\vert \leq 2 c, 𝔼\left[\psi _ {c}(𝒀)\right]=0$, and

$$
    𝔼\left[𝒀 \psi _ {c}(𝒀)^{\prime}\right]=𝔼\left[𝒀 𝒀^{\prime} \mathbb{1}\left\lbrace\left\vert 𝑿^{\prime} \Sigma^{-1} 𝒀\right\vert \leq c\right\rbrace\right] \stackrel{\text { def }}{=} \Sigma _ {c} .
$$

As $c \rightarrow \infty, \Sigma _ {c} \rightarrow 𝔼\left[𝒀 𝒀^{\prime}\right]=\Sigma$. Pick $c$ sufficiently large so that $\Sigma _ {c}\gt0$, which is feasible because ${\Sigma\gt0}$.

Define the auxiliary joint density function

$$
    f _ {\beta}(𝒚)=f(𝒚)\left(1+\psi _ {c}(𝒚)^{\prime} \Sigma _ {c}^{-1} 𝑿 \beta\right)
$$

for parameters $\beta$ in the set

$$
    B=\left\lbrace\beta \in ℝ^{m}:\Vert\beta\Vert \leq \frac{1}{2 c}\right\rbrace .
$$

The bounds imply that for $\beta \in B$ and all $𝒚$

$$
    \left\vert\psi _ {c}(𝒚)^{\prime} \Sigma _ {c}^{-1} 𝑿 \beta\right\vert\lt1 .
$$

This implies that $f _ {\beta}$ has the same support as $f$ and satisfies the bounds

$$
    0\lt f _ {\beta}(𝒚)\lt2 f(𝒚) . \qquad (4.61)
$$

We calculate that

$$
    \begin{aligned}
    \int f _ {\beta}(𝒚) d 𝒚 & =\int f(𝒚) d 𝒚+\int \psi _ {c}(𝒚)^{\prime} \Sigma _ {c}^{-1} 𝑿 \beta f _ {\beta}(𝒚) d 𝒚 \cr
    & =1+𝔼\left[\psi _ {c}(𝒀)\right]^{\prime} \Sigma _ {c}^{-1} 𝑿 \beta \cr
    & =1
    \end{aligned}
$$

the last equality because $𝔼\left[\psi _ {c}(𝒀)\right]=0$. Together, these facts imply that $f _ {\beta}$ is a valid density function, and over $\beta \in B$ is a parametric family for $𝒀$. Evaluated at $\beta _ {0}=0$, which is in the interior of $B$, we see $f _ {0}=f$. This means that $f _ {\beta}$ is a correctly-specified parametric family with the true parameter value $\beta _ {0}$.

Let $𝔼 _ {\beta}$ denote expectation under the density $f _ {\beta}$. The expectation of $𝒀$ in this model is

$$
    \begin{aligned}
    𝔼 _ {\beta}[𝒀] & =\int 𝒚 f _ {\beta}(𝒚) d 𝒚 \cr
    & =\int 𝒚 f(𝒚) d 𝒚+\int 𝒚 \psi _ {c}(𝒚)^{\prime} \Sigma _ {c}^{-1} 𝑿 \beta f _ {\beta}(𝒚) d 𝒚 \cr
    & =𝔼[𝒀]+𝔼\left[𝒀 \psi _ {c}(𝒀)^{\prime}\right] \Sigma _ {c}^{-1} 𝑿 \beta \cr
    & =𝑿 \beta
    \end{aligned}
$$

because $𝔼[𝒀]=0$ and $𝔼\left[𝒀 \psi _ {c}(𝒀)^{\prime}\right]=\Sigma _ {c}$. Thus, the model $f _ {\beta}$ is a linear regression with regression coefficient $\beta$.

The bound (4.61) implies

$$
    𝔼 _ {\beta}\left[\Vert 𝒀\Vert^{2}\right]=\int\Vert 𝒚\Vert^{2} f _ {\beta}(𝒚) d 𝒚 \leq 2 \int\Vert 𝒚\Vert^{2} f(𝒚) d 𝒚=2 𝔼\left[\Vert 𝒀\Vert^{2}\right]=2 \mathop{\mathrm{tr}}\nolimits(\Sigma)\lt\infty .
$$

This means that $f _ {\beta}$ has a finite variance for all $\beta \in B$.

The likelihood score for $f _ {\beta}$ is

$$
    \begin{aligned}
    S & =\left.\frac{\partial}{\partial \beta} \log f _ {\beta}(𝒀)\right\vert _ {\beta=0} \cr
    & =\left.\frac{\partial}{\partial \beta} \log \left(1+\psi _ {c}(𝒀)^{\prime} \Sigma _ {c}^{-1} 𝑿 \beta\right)\right\vert _ {\beta=0} \cr
    & =𝑿^{\prime} \Sigma _ {c}^{-1} \psi _ {c}(𝒀) .
    \end{aligned}
$$

The information matrix is

$$
    \begin{aligned}
    ℐ _ {c} & =𝔼\left[S S^{\prime}\right] \cr
    & =𝑿^{\prime} \Sigma _ {c}^{-1} 𝔼\left[\psi _ {c}(𝒀) \psi _ {c}(𝒀)^{\prime}\right] \Sigma _ {c}^{-1} 𝑿 \cr
    & \leq 𝑿^{\prime} \Sigma _ {c}^{-1} 𝑿, \qquad (4.62)
    \end{aligned}
$$

where the inequality is

$$
    𝔼\left[\psi _ {c}(𝒀) \psi _ {c}(𝒀)^{\prime}\right]=\Sigma _ {c}-𝔼\left[𝒀 \mathbb{1}\left\lbrace\left\vert 𝑿^{\prime} \Sigma^{-1} 𝒀\right\vert \leq c\right\rbrace\right] 𝔼\left[𝒀 \mathbb{1}\left\lbrace\left\vert 𝑿^{\prime} \Sigma^{-1} 𝒀\right\vert \leq c\right\rbrace\right]^{\prime} \leq \Sigma _ {c} .
$$

By assumption, the estimator $\widetilde{\beta}$ is unbiased for $\beta$. The model $f _ {\beta}$ is regular (it is correctly specified as it contains the true density $f$, the support of $𝒀$ does not depend on $\beta$, and the true value $\beta _ {0}=0$ lies in the interior of $B$ ). Thus by the Cramér-Rao Theorem (Theorem 10.6 of *Probability and Statistics for Economists*)

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\beta}] \geq ℐ _ {c}^{-1} \geq\left(𝑿^{\prime} \Sigma _ {c}^{-1} 𝑿\right)^{-1}
$$

where the second inequality is (4.62). Since this holds for all $c$, and $\Sigma _ {c} \rightarrow \Sigma$ as $c \rightarrow \infty$,

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\beta}] \geq \limsup _ {c \rightarrow \infty}\left(𝑿^{\prime} \Sigma _ {c}^{-1} 𝑿\right)^{-1}=\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} .
$$

This is the variance lower bound.

**Note (printed slip).** In the proof, the calculation of ∫ f_β(y) dy and the calculation of E_β[Y] each print f_β(y) inside the second integral on the right-hand side. Expanding the definition f_β(y) = f(y)(1 + ψ_c(y)′ Σ_c⁻¹ X β) gives f(y) there, and the following line of each calculation agrees with f(y): its expectations E[ψ_c(Y)] and E[Y ψ_c(Y)′] are taken under f.

**Note (addendum).** The proof asserts that the truncation function satisfies &#124;ψ_c(y)&#124; ≤ 2c. As printed, the indicator in ψ_c restricts only X′Σ⁻¹y, a vector with as many elements as β, and so leaves y unbounded in the other directions of ℝⁿ whenever n exceeds the number of coefficients. The stated bound, and the bound &#124;ψ_c(y)′ Σ_c⁻¹ X β&#124; < 1 that the proof draws from it, therefore do not follow from the definition as printed.

**Note (addendum).** Mathematical completion (exact unbiasedness scope and complete Radon–Nikodym proof): Fix a realization of $𝑿 \in ℝ^{n \times k}$ with $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, symmetric positive definite $\Sigma = \Sigma(𝑿) \gt 𝟎$ (so $𝑿'\Sigma^{-1}𝑿 \gt 𝟎$ by `Theorem A.4` item 1), and $\sigma^{2} \in (0, \infty)$. Just as in `Theorem 4.4` (Hansen (2022, Theorem 1); Pötscher and Preinerstorfer (2022)), for nonlinear estimators $\widetilde{\beta}(𝒀, 𝑿)$, conditional unbiasedness $𝔼 _ {P}[\widetilde{\beta}(𝒀, 𝑿) \mid 𝑿] = \beta(P)$ must hold across the **unrestricted finite-variance linear CEF class** $𝒫 _ {\mathrm{CEF}}(𝑿) := \lbrace P \text{ on } ℝ^{n} : \exists \beta \in ℝ^{k},\thinspace 𝔼 _ {P}[𝒀] = 𝑿\beta,\thinspace 𝔼 _ {P}\Vert 𝒀\Vert^{2} \lt \infty\rbrace$ (which $\widetilde{\beta} _ {\mathrm{gls}}$ satisfies), while $\mathop{\mathrm{var}}\nolimits _ {P _ {0}}[𝒀] = \sigma^{2}\Sigma$ is evaluated at $P _ {0} \in 𝒫 _ {\mathrm{CEF}}(𝑿)$ (restricting unbiasedness to $\text{fixed-}\Sigma$ laws fails by transforming $\widetilde{𝒀} = \Sigma^{-1/2}𝒀$ to the counterexample in `Theorem 4.4`). *Complete proof repairing Section 4.24*: Assume $𝔼 _ {P _ {0}}\Vert\widetilde{\beta}(𝒀)\Vert^{2} \lt \infty$, set $𝒆(𝒚) := 𝒚 - 𝑿\beta _ {0}$, and define the **globally bounded** truncation $\boldsymbol{\psi} _ {c}(𝒚) := 𝒆(𝒚)\mathbb{1}\lbrace\Vert 𝒆(𝒚)\Vert \le c\rbrace - 𝔼 _ {P _ {0}}[𝒆(𝒀)\mathbb{1}\lbrace\Vert 𝒆(𝒀)\Vert \le c\rbrace]$ on $ℝ^{n}$ (replacing $\mathbb{1}\lbrace\vert 𝑿'\Sigma^{-1}𝒚\vert \le c\rbrace$, which is unbounded on $\ker(𝑿'\Sigma^{-1})$ whenever $n \gt k$). Then $\Vert\boldsymbol{\psi} _ {c}(𝒚)\Vert \le 2c$ for all $𝒚 \in ℝ^{n}$, $𝔼 _ {P _ {0}}[\boldsymbol{\psi} _ {c}(𝒀)] = 𝟎$, and $\Sigma _ {c} := 𝔼 _ {P _ {0}}[𝒆(𝒀)\boldsymbol{\psi} _ {c}(𝒀)'] = 𝔼 _ {P _ {0}}[𝒆(𝒀)𝒆(𝒀)'\mathbb{1}\lbrace\Vert 𝒆(𝒀)\Vert \le c\rbrace] \to \sigma^{2}\Sigma \gt 𝟎$ as $c \to \infty$ by Dominated Convergence. Choose $c _ {0} \gt 0$ so $\Sigma _ {c} \gt 𝟎$ for all $c \ge c _ {0}$, and set $r _ {c} := \bigl(4c(\Vert\Sigma _ {c}^{-1}𝑿\Vert _ {\mathrm{op}} + 1)\bigr)^{-1} \gt 0$. For every $\delta \in ℝ^{k}$ with $\Vert\delta\Vert \le r _ {c}$, $\vert\boldsymbol{\psi} _ {c}(𝒚)'\Sigma _ {c}^{-1}𝑿\delta\vert \lt 1/2$ everywhere on $ℝ^{n}$, so the Radon–Nikodym tilt $dP _ {c,\delta}(𝒚) := (1 + \boldsymbol{\psi} _ {c}(𝒚)'\Sigma _ {c}^{-1}𝑿\delta)\thinspace dP _ {0}(𝒚)$ defines a probability measure $P _ {c,\delta} \in 𝒫 _ {\mathrm{CEF}}(𝑿)$ (requiring no joint density $f$) with $\int 𝒚\thinspace dP _ {c,\delta}(𝒚) = 𝑿\beta _ {0} + \Sigma _ {c}\Sigma _ {c}^{-1}𝑿\delta = 𝑿(\beta _ {0} + \delta)$ and $𝔼 _ {P _ {c,\delta}}\Vert 𝒀\Vert^{2} \le \frac{3}{2}𝔼 _ {P _ {0}}\Vert 𝒀\Vert^{2} \lt \infty$. Unbiasedness of $\widetilde{\beta}$ at $P _ {c,\delta}$ gives $\delta = 𝔼 _ {P _ {0}}[(\widetilde{\beta}(𝒀) - \beta _ {0})\boldsymbol{\psi} _ {c}(𝒀)']\Sigma _ {c}^{-1}𝑿\delta$ for all $\Vert\delta\Vert \le r _ {c}$, hence $𝔼 _ {P _ {0}}[(\widetilde{\beta}(𝒀) - \beta _ {0})\boldsymbol{\psi} _ {c}(𝒀)']\Sigma _ {c}^{-1}𝑿 = 𝑰 _ {k}$ (without invoking `hansen_2022_probabilitystatistics :: Theorem 10.6`). Letting $c \to \infty$ via $L^{2}(P _ {0})$ Dominated Convergence ($\boldsymbol{\psi} _ {c}(𝒀) \to 𝒆(𝒀)$ in $L^{2}(P _ {0})$ and $\Sigma _ {c}^{-1} \to \sigma^{-2}\Sigma^{-1}$) yields $\mathop{\mathrm{cov}}\nolimits _ {P _ {0}}(\widetilde{\beta}, \widetilde{\beta} _ {\mathrm{gls}}) = 𝔼 _ {P _ {0}}[(\widetilde{\beta} - \beta _ {0})𝒆(𝒀)']\Sigma^{-1}𝑿(𝑿'\Sigma^{-1}𝑿)^{-1} = \sigma^{2}(𝑿'\Sigma^{-1}𝑿)^{-1} = \mathop{\mathrm{var}}\nolimits _ {P _ {0}}[\widetilde{\beta} _ {\mathrm{gls}}]$, so $\mathop{\mathrm{var}}\nolimits _ {P _ {0}}[\widetilde{\beta}] - \sigma^{2}(𝑿'\Sigma^{-1}𝑿)^{-1} = \mathop{\mathrm{var}}\nolimits _ {P _ {0}}[\widetilde{\beta} - \widetilde{\beta} _ {\mathrm{gls}}] \ge 𝟎$, with equality iff $\widetilde{\beta} = \widetilde{\beta} _ {\mathrm{gls}}$ $P _ {0}$-a.s.

**Note.** Section 4.24 gives the joint proof. The homoskedastic bound follows as a special case of the generalized bound. Section 4.9 Generalized Least Squares. Source passage: Ch_04/Ch_04.md, lines 512-516; proof lines 1629-1744; manuscript p. 108.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Hansen, Bruce E. (2022): “A modern Gauss-Markov theorem,” *Econometrica*, 90, 1283-1294. · [DOI 10.3982/ecta19255](https://doi.org/10.3982/ecta19255) (3) Newey, Whitney K. (1990): “Semiparametric efficiency bounds,” *Journal of Applied Econometrics*, 5, 99-135. · [DOI 10.1002/jae.3950050202](https://doi.org/10.1002/jae.3950050202) (4) Pötscher, Benedikt M. and David Preinerstorfer (2022): “A modern Gauss-Markov theorem? Really?” arXiv preprint 2203.01425. · [DOI 10.48550/arXiv.2203.01425](https://doi.org/10.48550/arXiv.2203.01425)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L5383-L5851). Also: [`theorem_4_5_eq_iff`](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L5853-L5966)

---

### Definition (4.9 generalized least squares estimator)

**Depends on:** Definition (4.9 generalized linear regression covariance model)

**Statement.**
Take the linear model (4.17) and pre-multiply by $\Sigma^{-1 / 2}$. This produces the equation $\widetilde{𝒀}=\widetilde{𝑿} \beta+\widetilde{𝒆}$ where $\widetilde{𝒀}=\Sigma^{-1 / 2} 𝒀, \widetilde{𝑿}=\Sigma^{-1 / 2} 𝑿$, and $\widetilde{𝒆}=\Sigma^{-1 / 2} 𝒆$. Consider OLS estimation of $\beta$ in this equation.

$$
    \begin{aligned}
    \widetilde{\beta} _ {\text {gls }} & =\left(\widetilde{𝑿}^{\prime} \widetilde{𝑿}\right)^{-1} \widetilde{𝑿}^{\prime} \widetilde{𝒀} \cr
    & =\left(\left(\Sigma^{-1 / 2} 𝑿\right)^{\prime}\left(\Sigma^{-1 / 2} 𝑿\right)\right)^{-1}\left(\Sigma^{-1 / 2} 𝑿\right)^{\prime}\left(\Sigma^{-1 / 2} 𝒀\right) \cr
    & =\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} 𝑿^{\prime} \Sigma^{-1} 𝒀 . \qquad (4.22)
    \end{aligned}
$$

This is called the **Generalized Least Squares** (GLS) estimator of $\beta$.

In the linear regression model with independent observations and known conditional variances, so that $\Sigma=𝑫=\mathop{\mathrm{diag}}\nolimits\left(\sigma _ {1}^{2}, \ldots, \sigma _ {n}^{2}\right)$, the GLS estimator takes the form

$$
    \begin{aligned}
    \widetilde{\beta} _ {\text {gls }} & =\left(𝑿^{\prime} 𝑫^{-1} 𝑿\right)^{-1} 𝑿^{\prime} 𝑫^{-1} 𝒀 \cr
    & =\left(\sum _ {i=1}^{n} \mkern0mu \sigma _ {i}^{-2} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \sigma _ {i}^{-2} X _ {i} Y _ {i}\right) .
    \end{aligned}
$$

The assumption ${\Sigma\gt0}$ in this case reduces to $\sigma _ {i}^{2}\gt0$ for $i=1, \ldots n$.

**Referenced equations:**

$$
    𝒀=𝑿 \beta+𝒆 . \qquad (4.17)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (4.22) requires $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and symmetric positive definite $\Sigma = \Sigma(𝑿) \gt 𝟎$: by `Definition (A.13 matrix square root)` and `Theorem A.4`, the principal symmetric square root $\Sigma^{1/2} \gt 𝟎$ and its inverse $\Sigma^{-1/2} = (\Sigma^{1/2})^{-1} \gt 𝟎$ are symmetric and nonsingular, so $\mathop{\mathrm{rank}}\nolimits(\widetilde{𝑿}) = \mathop{\mathrm{rank}}\nolimits(\Sigma^{-1/2}𝑿) = \mathop{\mathrm{rank}}\nolimits(𝑿) = k$ and $\widetilde{𝑿}'\widetilde{𝑿} = 𝑿'\Sigma^{-1}𝑿 \gt 𝟎$ is strictly positive definite (and $(𝑿'\Sigma^{-1}𝑿)^{-1}𝑿'\Sigma^{-1}𝒀$ does not depend on which square-root factor $𝑩$ satisfying $\Sigma = 𝑩𝑩'$ is used). Note that in the independent heteroskedastic specialization $\Sigma = 𝑫 = \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{2}, \dots, \sigma _ {n}^{2})$, the scale $\sigma^{2}$ in (4.19) is normalized to ${1}$, which leaves $\widetilde{\beta} _ {\mathrm{gls}}$ unchanged.

**Note.** The second passage specializes GLS to inverse-variance weighting under independent observations with known positive conditional variances. Section 4.9 Generalized Least Squares. Source passage: Ch_04/Ch_04.md, lines 523-533, 551-560; manuscript p. 108.

---

### Result (4.9 GLS moments and efficiency)

**Depends on:** Definition (4.9 generalized least squares estimator), Theorem 4.5

**Regime.** Linear regression with full column rank and a known positive definite covariance factor; inherited: the model (4.17)–(4.19).

**Delivers.** Conditional unbiasedness of GLS and attainment of the covariance lower bound.

**Statement.**
This shows that the GLS estimator is unbiased and has a covariance matrix which equals the lower bound from Theorem 4.5. This shows that the lower bound is sharp. GLS is thus efficient in the class of unbiased estimators.

**Proof.**
You can calculate that

$$
    \begin{gathered}
    𝔼\left[\widetilde{\beta} _ {\text {gls }} \mid 𝑿\right]=\beta  \qquad (4.23)
    \end{gathered}
$$

$$
    \begin{gathered}
    \mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {\text {gls }} \mid 𝑿\right]=\sigma^{2}\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} . \qquad (4.24)
    \end{gathered}
$$

**Note (addendum).** Mathematical completion (omitted proof of (4.23)–(4.24) and classical Aitken BLUE proof): Assume (4.17)–(4.19) with $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $0 \le \sigma^{2} \lt \infty$, and $\sigma(𝑿)$-measurable symmetric $\Sigma \gt 𝟎$ on the conditioning event. Substituting $𝒀 = 𝑿\beta + 𝒆$ into (4.22) gives $\widetilde{\beta} _ {\mathrm{gls}} - \beta = (𝑿'\Sigma^{-1}𝑿)^{-1}𝑿'\Sigma^{-1}𝒆$. Pulling out the $\sigma(𝑿)$-measurable matrix $(𝑿'\Sigma^{-1}𝑿)^{-1}𝑿'\Sigma^{-1}$ via `Theorem 2.3` yields $𝔼[\widetilde{\beta} _ {\mathrm{gls}} - \beta \mid 𝑿] = (𝑿'\Sigma^{-1}𝑿)^{-1}𝑿'\Sigma^{-1}𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s., proving (4.23), and $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} _ {\mathrm{gls}} \mid 𝑿] = (𝑿'\Sigma^{-1}𝑿)^{-1}𝑿'\Sigma^{-1}(\sigma^{2}\Sigma)\Sigma^{-1}𝑿(𝑿'\Sigma^{-1}𝑿)^{-1} = \sigma^{2}(𝑿'\Sigma^{-1}𝑿)^{-1}$, proving (4.24). Directly within the linear unbiased class $\widetilde{\beta} = 𝑨(𝑿)'𝒀$ ($𝑨'𝑿 = 𝑰 _ {k}$, cf. `Exercise 4.6`), setting $𝑪 := 𝑨 - \Sigma^{-1}𝑿(𝑿'\Sigma^{-1}𝑿)^{-1}$ gives $𝑿'𝑪 = 𝑰 _ {k} - 𝑰 _ {k} = 𝟎$, so $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] - \mathop{\mathrm{var}}\nolimits[\widetilde{\beta} _ {\mathrm{gls}} \mid 𝑿] = \sigma^{2}\bigl(𝑨'\Sigma 𝑨 - (𝑿'\Sigma^{-1}𝑿)^{-1}\bigr) = \sigma^{2}𝑪'\Sigma 𝑪 \ge 𝟎$ by `Theorem A.4` item 1 (Horn and Johnson (2012, Observation 7.1.8); Aitken (1935)), with equality when $\sigma^{2} \gt 0$ iff $𝑪 = 𝟎$ ($\widetilde{\beta} = \widetilde{\beta} _ {\mathrm{gls}}$). Note that if $\Sigma$ is misspecified or replaced by a data-dependent $\widehat{\Sigma}(𝒀, 𝑿)$ (FGLS), exact finite-sample unbiasedness and (4.24) no longer hold without additional symmetry conditions.

**Note.** The two displays immediately before the conclusion state the conditional moments. Comparing the second display with Theorem 4.5 gives efficiency. The moment calculations themselves are left to the reader. Section 4.9 Generalized Least Squares. Source passage: Ch_04/Ch_04.md, lines 549-549; proof lines 535-547; manuscript p. 108.

**Note (references).** (1) Aitken, Alexander C. (1935): “On least squares and linear combination of observations,” *Proceedings of the Royal Society of Edinburgh*, 55, 42-48. · [DOI 10.1017/s0370164600014346](https://doi.org/10.1017/s0370164600014346) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L5284-L5350). Also: [`result_4_9_gls_moments_efficiency_unbiased`](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L5352-L5381)

---

### Result (4.10 conditional moments of residuals)

**Depends on:** Assumption 4.1, Assumption 4.2, Assumption 4.3, Result (4.6 conditional error covariance matrix)

**Regime.** i.i.d. linear regression with finite second moments; the scalar variance formula assumes conditional homoskedasticity; inherited: Assumptions 4.1–4.3

**Delivers.** conditional residual mean and covariance, including the leverage factor in the scalar variance

**Statement.**
In particular, for a single observation $i$ we can find the variance of $\widehat{e} _ {i}$ by taking the $i^{t h}$ diagonal element of (4.26). Since the $i^{t h}$ diagonal element of $𝑴$ is $1-h _ {i i}$ as defined in (3.40) we obtain

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{e} _ {i} \mid 𝑿\right]=𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]=\left(1-h _ {i i}\right) \sigma^{2} . \qquad (4.27)
$$

As this variance is a function of $h _ {i i}$ and hence $X _ {i}$ the residuals $\widehat{e} _ {i}$ are heteroskedastic even if the errors $e _ {i}$ are homoskedastic. Notice as well that (4.27) implies $\widehat{e} _ {i}^{2}$ is a biased estimator of $\sigma^{2}$.

**Referenced equations:**

$$
    h _ {i i}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} . \qquad (3.40)
$$

$$
    \widehat{𝒆}=𝑴 𝒀=𝑴(𝑿 \beta+𝒆)=𝑴 𝒆 \qquad (3.24)
$$

$$
    𝑫=\mathop{\mathrm{diag}}\nolimits\left(\sigma _ {1}^{2}, \ldots, \sigma _ {n}^{2}\right)=\left(\begin{array}{cccc}
    \sigma _ {1}^{2} & 0 & \cdots & 0 \cr
    0 & \sigma _ {2}^{2} & \cdots & 0 \cr
    \vdots & \vdots & \ddots & \vdots \cr
    0 & 0 & \cdots & \sigma _ {n}^{2}
    \end{array}\right) . \qquad (4.8)
$$

**Proof.**
What are some properties of the residuals $\widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta}$ and prediction errors $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {(-i)}$ in the context of the linear regression model?

Recall from (3.24) that we can write the residuals in vector notation as $\widehat{𝒆}=𝑴 𝒆$ where $𝑴=𝑰 _ {n}-$ $𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$ is the orthogonal projection matrix. Using the properties of conditional expectation

$$
    𝔼[\widehat{𝒆} \mid 𝑿]=𝔼[𝑴 𝒆 \mid 𝑿]=𝑴 𝔼[𝒆 \mid 𝑿]=0
$$

and

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{𝒆} \mid 𝑿]=\mathop{\mathrm{var}}\nolimits[𝑴 𝒆 \mid 𝑿]=𝑴 \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] 𝑴=𝑴 𝑫 𝑴 \qquad (4.25)
$$

where $𝑫$ is defined in (4.8).

We can simplify this expression under the assumption of conditional homoskedasticity

$$
    𝔼\left[e^{2} \mid X\right]=\sigma^{2} .
$$

In this case (4.25) simplifies to

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{𝒆} \mid 𝑿]=𝑴 \sigma^{2} . \qquad (4.26)
$$

**Note (addendum).** Mathematical completion (general heteroskedastic residual variance formula and singular covariance structure): Assume $n \ge k \ge 1$, `Assumption 4.1`, `Assumption 4.2`, and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event. Writing $𝑴 = 𝑰 _ {n} - 𝑷$ where $𝑷 = (P _ {i j}) = 𝑿(𝑿'𝑿)^{-1}𝑿'$ has diagonal leverages $P _ {i i} = h _ {i i}$ and satisfies $\sum _ {j=1}^{n}P _ {ij}^{2} = (𝑷^{2}) _ {ii} = P _ {ii} = h _ {ii}$ by symmetry and idempotence (`Theorem 3.3`), the $(i, i)$ diagonal entry of $\mathop{\mathrm{var}}\nolimits[\widehat{𝒆} \mid 𝑿] = 𝑴𝑫𝑴$ in (4.25) under **arbitrary heteroskedasticity** $𝑫 = \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{2}, \dots, \sigma _ {n}^{2})$ expands explicitly as $\mathop{\mathrm{var}}\nolimits[\widehat{e} _ {i} \mid 𝑿] = 𝔼[\widehat{e} _ {i}^{2} \mid 𝑿] = \sum _ {j=1}^{n}M _ {ij}^{2}\sigma _ {j}^{2} = (1 - h _ {ii})^{2}\sigma _ {i}^{2} + \sum _ {j \ne i}P _ {ij}^{2}\sigma _ {j}^{2} = (1 - 2h _ {ii})\sigma _ {i}^{2} + \sum _ {j=1}^{n}P _ {ij}^{2}\sigma _ {j}^{2}$! Under `Assumption 4.3` ($\sigma _ {j}^{2} \equiv \sigma^{2}$), $\sum _ {j=1}^{n}P _ {ij}^{2}\sigma^{2} = h _ {ii}\sigma^{2}$ immediately simplifies $(1 - 2h _ {ii})\sigma^{2} + h _ {ii}\sigma^{2} = (1 - h _ {ii})\sigma^{2}$ in (4.27) (equivalently via $𝑴𝑰 _ {n}𝑴 = 𝑴^{2} = 𝑴$). Note also that even under homoskedasticity, $\mathop{\mathrm{cov}}\nolimits(\widehat{e} _ {i}, \widehat{e} _ {j} \mid 𝑿) = -P _ {ij}\sigma^{2}$ ($i \ne j$) is generally nonzero and $\mathop{\mathrm{rank}}\nolimits(\mathop{\mathrm{var}}\nolimits[\widehat{𝒆} \mid 𝑿]) = \mathop{\mathrm{rank}}\nolimits(𝑴) = n - k \lt n$ whenever $\sigma^{2} \gt 0$ and $k \ge 1$.

**Note.** Section 4.10 applies the residual projection matrix to the error vector and then imposes homoskedasticity. Section 4.10 Residuals. Source passage: Ch_04/Ch_04.md, lines 594-600; proof lines 566-592; manuscript p. 109.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L224-L281)

---

### Result (4.10 conditional moments of prediction errors)

**Depends on:** Result (4.10 conditional moments of residuals), Assumption 4.3

**Regime.** i.i.d. linear regression with finite second moments with conditional homoskedasticity for the last variance formula and the leave-one-out prediction errors defined; inherited: Assumptions 4.1–4.3

**Delivers.** conditional mean and covariance of leave-one-out prediction errors

**Statement.**
The variance of the $i^{t h}$ prediction error is then

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits\left[\widetilde{e} _ {i} \mid 𝑿\right] & =𝔼\left[\widetilde{e} _ {i}^{2} \mid 𝑿\right] \cr
    & =\left(1-h _ {i i}\right)^{-1}\left(1-h _ {i i}\right)\left(1-h _ {i i}\right)^{-1} \sigma^{2} \cr
    & =\left(1-h _ {i i}\right)^{-1} \sigma^{2} .
    \end{aligned}
$$

**Referenced equations:**

$$
    \widetilde{𝒆}=𝑴^{\ast} \widehat{𝒆} . \qquad (3.45)
$$

**Proof.**
Similarly, recall from (3.45) that the prediction errors $\widetilde{e} _ {i}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i}$ can be written in vector notation as $\widetilde{𝒆}=𝑴^{\ast} \widehat{𝒆}$ where $𝑴^{\ast}$ is a diagonal matrix with $i^{t h}$ diagonal element $\left(1-h _ {i i}\right)^{-1}$. Thus $\widetilde{𝒆}=𝑴^{\ast} 𝑴 𝒆$. We can calculate that

$$
    𝔼[\tilde{𝒆} \mid 𝑿]=𝑴^{\ast} 𝑴 𝔼[𝒆 \mid 𝑿]=0
$$

and

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{𝒆} \mid 𝑿]=𝑴^{\ast} 𝑴 \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] 𝑴 𝑴^{\ast}=𝑴^{\ast} 𝑴 𝑫 𝑴 𝑴^{\ast}
$$

which simplifies under homoskedasticity to

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{𝒆} \mid 𝑿]=𝑴^{\ast} 𝑴 𝑴 𝑴^{\ast} \sigma^{2}=𝑴^{\ast} 𝑴 𝑴^{\ast} \sigma^{2} .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\widetilde{𝒆} = 𝑴^{\ast}\widehat{𝒆}$ requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and the **strict leverage bound** $\bar{h} := \max _ {1 \le i \le n} h _ {ii} \lt 1$ on the conditioning event (equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-i)}) = k$ for every $i = 1, \dots, n$, since `Theorem A.1` item 8 gives $\det(𝑿'𝑿 - X _ {i}X _ {i}') = (1 - h _ {ii})\det(𝑿'𝑿)$; counterexample: in `Example (4.16 singleton dummy variable)` where $h _ {11} = 1$, $1 - h _ {11} = 0$ and $\widetilde{e} _ {1}$ does not exist). Under `Assumption 4.1`, `Assumption 4.2`, and $\bar{h} \lt 1$, reading the $i$-th diagonal entry of $𝑴^{\ast}𝑴𝑫𝑴𝑴^{\ast}$ gives the exact heteroskedastic second moment $𝔼[\widetilde{e} _ {i}^{2} \mid 𝑿] = (1 - h _ {ii})^{-2}\bigl[(1 - h _ {ii})^{2}\sigma _ {i}^{2} + \sum _ {j \ne i}P _ {ij}^{2}\sigma _ {j}^{2}\bigr] = \sigma _ {i}^{2} + (1 - h _ {ii})^{-2}\sum _ {j \ne i}P _ {ij}^{2}\sigma _ {j}^{2} \ge \sigma _ {i}^{2}$, which under `Assumption 4.3` ($\sigma _ {j}^{2} \equiv \sigma^{2}$, using $\sum _ {j \ne i}P _ {ij}^{2} = h _ {ii} - h _ {ii}^{2} = h _ {ii}(1 - h _ {ii}){}$) reduces to $\sigma^{2} + (1 - h _ {ii})^{-1}h _ {ii}\sigma^{2} = (1 - h _ {ii})^{-1}\sigma^{2}$.

**Note.** Section 4.10 scales the residual vector by the diagonal matrix of inverse leverage adjustments. Section 4.10 Residuals. Source passage: Ch_04/Ch_04.md, lines 620-628; proof lines 602-618; manuscript p. 109.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L283-L351)

---

### Definition (4.10 standardized residuals)

**Depends on:** Assumption 4.2

**Statement.**
A residual with constant conditional variance can be obtained by rescaling. The **standardized residuals** are

$$
    \bar{e} _ {i}=\left(1-h _ {i i}\right)^{-1 / 2} \widehat{e} _ {i}, \qquad (4.28)
$$

and in vector notation

$$
    \overline{𝒆}=\left(\bar{e} _ {1}, \ldots, \bar{e} _ {n}\right)^{\prime}=𝑴^{\ast 1 / 2} 𝑴𝒆 . \qquad (4.29)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\bar{e} _ {i} = (1 - h _ {ii})^{-1/2}\widehat{e} _ {i}$ and $𝑴^{\ast1/2} = \mathop{\mathrm{diag}}\nolimits((1 - h _ {11})^{-1/2}, \dots, (1 - h _ {nn})^{-1/2})$ requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ so that $1 - h _ {ii} \gt 0$ for every $i = 1, \dots, n$ (note $\sum _ {i=1}^{n}h _ {ii} = k$ by `Theorem 3.6`, so $n = k$ forces $h _ {i i} = 1$ for all $i$ and leaves $\bar{e} _ {i} = 0/0$ undefined).

**Note.** Section 4.10 defines the diagonal matrix in (4.29) immediately before its prediction-error calculation, using (3.45). Section 4.10 Residuals. Source passage: Ch_04/Ch_04.md, lines 630-640; manuscript p. 109.

---

### Result (4.10 conditional variance of standardized residuals)

**Depends on:** Definition (4.10 standardized residuals), Result (4.10 conditional moments of residuals), Assumption 4.3

**Regime.** i.i.d. linear regression with finite second moments with conditional homoskedasticity and the standardized residuals defined; inherited: Assumptions 4.1–4.3

**Delivers.** conditional second moment and variance of each standardized residual equal the error variance

**Statement.**

$$
    \mathop{\mathrm{var}}\nolimits\left[\bar{e} _ {i} \mid 𝑿\right]=𝔼\left[\bar{e} _ {i}^{2} \mid 𝑿\right]=\sigma^{2}
$$

and thus these standardized residuals have the same bias and variance as the original errors when the latter are homoskedastic.

**Proof.**
From the above calculations, under homoskedasticity,

$$
    \mathop{\mathrm{var}}\nolimits[\overline{𝒆} \mid 𝑿]=𝑴^{\ast 1 / 2} 𝑴 𝑴^{\ast 1 / 2} \sigma^{2}
$$

**Note (addendum).** Mathematical completion: Requires $n \gt k \ge 1$, `Assumption 4.1`, `Assumption 4.2`, `Assumption 4.3`, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ on the conditioning event (Horn, Horn, and Duncan (1975)). Conditional on $𝑿$, $𝔼[\bar{𝒆} \mid 𝑿] = 𝑴^{\ast1/2}𝑴𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s., and the $(i, i)$ diagonal entry of $\mathop{\mathrm{var}}\nolimits[\bar{𝒆} \mid 𝑿] = 𝑴^{\ast1/2}𝑴𝑴^{\ast1/2}\sigma^{2}$ equals $(1 - h _ {ii})^{-1/2}M _ {ii}(1 - h _ {ii})^{-1/2}\sigma^{2} = (1 - h _ {ii})^{-1}(1 - h _ {ii})\sigma^{2} = \sigma^{2}$ (note that off-diagonal covariances $\mathop{\mathrm{cov}}\nolimits(\bar{e} _ {i}, \bar{e} _ {j} \mid 𝑿) = -P _ {ij}(1 - h _ {ii})^{-1/2}(1 - h _ {jj})^{-1/2}\sigma^{2}$ remain nonzero in general, and under heteroskedasticity $𝔼[\bar{e} _ {i}^{2} \mid 𝑿] = (1 - h _ {ii})\sigma _ {i}^{2} + (1 - h _ {ii})^{-1}\sum _ {j \ne i}P _ {ij}^{2}\sigma _ {j}^{2} = \sigma _ {i}^{2} + (1 - h _ {ii})^{-1}\sum _ {j \ne i}P _ {ij}^{2}(\sigma _ {j}^{2} - \sigma _ {i}^{2})$ differs from $\sigma _ {i}^{2}$ unless $\sigma _ {j}^{2}$ is constant).

**Note.** The paragraph following (4.29) gives the covariance matrix and reads off the scalar variance. Section 4.10 Residuals. Source passage: Ch_04/Ch_04.md, lines 650-654; proof lines 642-646; manuscript p. 109.

**Note (references).** (1) Horn, S. D., R. A. Horn, and D. B. Duncan. (1975): “Estimating heteroscedastic variances in linear model,” *Journal of the American Statistical Association*, 70, 380-385. · [DOI 10.1080/01621459.1975.10479877](https://doi.org/10.1080/01621459.1975.10479877)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L353-L405)

---

### Definition (4.11 moment estimator of error variance)

**Depends on:** none

**Statement.**
The error variance $\sigma^{2}=𝔼\left[e^{2}\right]$ can be a parameter of interest even in a heteroskedastic regression or a projection model. $\sigma^{2}$ measures the variation in the "unexplained" part of the regression. Its method of moments estimator (MME) is the sample average of the squared residuals:

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} .
$$

**Note (addendum).** Mathematical completion: Requires $n \ge 1$; because $\widehat{𝒀} = 𝑷 _ {\mathop{\mathrm{col}}\nolimits(𝑿)}𝒀$ is the unique Euclidean orthogonal projection of $𝒀$ onto $\mathop{\mathrm{col}}\nolimits(𝑿)$ even when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$, the residual vector $\widehat{𝒆} = 𝒀 - \widehat{𝒀}$ and $\widehat{\sigma}^{2} = n^{-1}\Vert\widehat{𝒆}\Vert^{2} \ge 0$ are always uniquely defined, while finiteness of $\sigma^{2} = 𝔼[e^{2}]$ holds under `Assumption 4.2` (or `Definition (3.2 population linear projection)` with $𝔼[Y^{2}] \lt \infty$).

**Note.** Section 4.11 Estimation of Error Variance. Source passage: Ch_04/Ch_04.md, lines 658-662; manuscript p. 110.

---

### Result (4.11 bias of the residual variance estimator)

**Depends on:** Definition (4.11 moment estimator of error variance), Result (4.10 conditional moments of residuals), Assumption 4.1, Assumption 4.2, Assumption 4.3, Result (4.6 conditional error covariance matrix), Theorem 3.6

**Regime.** i.i.d. linear regression with finite second moments; the scale form of the bias assumes conditional homoskedasticity; inherited: Assumptions 4.1–4.3

**Delivers.** conditional expectation of the residual mean square and its downward bias under homoskedasticity

**Statement.**
Adding the assumption of conditional homoskedasticity $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$ so that $𝑫=𝑰 _ {n} \sigma^{2}$, then (4.30) simplifies to

$$
    𝔼\left[\widehat{\sigma}^{2} \mid 𝑿\right]=\frac{1}{n} \mathop{\mathrm{tr}}\nolimits\left(𝑴 \sigma^{2}\right)=\sigma^{2}\left(\frac{n-k}{n}\right)
$$

the final equality by (3.22). This calculation shows that $\widehat{\sigma}^{2}$ is biased towards zero. The order of the bias depends on $k / n$, the ratio of the number of estimated coefficients to the sample size.

**Referenced equations:**

$$
    \mathop{\mathrm{tr}}\nolimits 𝑴=n-k . \qquad (3.22)
$$

$$
    \widehat{\sigma}^{2}=n^{-1} \widehat{𝒆}^{\prime} \widehat{𝒆}=n^{-1} 𝒆^{\prime} 𝑴 𝑴 𝒆=n^{-1} 𝒆^{\prime} 𝑴 𝒆 \qquad (3.28)
$$

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{e} _ {i} \mid 𝑿\right]=𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]=\left(1-h _ {i i}\right) \sigma^{2} . \qquad (4.27)
$$

**Proof.**
In the linear regression model we can calculate the expectation of $\widehat{\sigma}^{2}$. From (3.28) and the properties of the trace operator observe that

$$
    \widehat{\sigma}^{2}=\frac{1}{n} 𝒆^{\prime} 𝑴 𝒆=\frac{1}{n} \mathop{\mathrm{tr}}\nolimits\left(𝒆^{\prime} 𝑴 𝒆\right)=\frac{1}{n} \mathop{\mathrm{tr}}\nolimits\left(𝑴 𝒆 𝒆^{\prime}\right) .
$$

Then

$$
    \begin{aligned}
    𝔼\left[\widehat{\sigma}^{2} \mid 𝑿\right] & =\frac{1}{n} \mathop{\mathrm{tr}}\nolimits\left(𝔼\left[𝑴 𝒆 𝒆^{\prime} \mid 𝑿\right]\right) \cr
    & =\frac{1}{n} \mathop{\mathrm{tr}}\nolimits\left(𝑴 𝔼\left[𝒆 𝒆^{\prime} \mid 𝑿\right]\right) \cr
    & =\frac{1}{n} \mathop{\mathrm{tr}}\nolimits(𝑴 𝑫)  \qquad (4.30)\cr
    & =\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right) \sigma _ {i}^{2} .
    \end{aligned}
$$

The final equality holds because the trace is the sum of the diagonal elements of $𝑴 𝑫$, and because $𝑫$ is diagonal the diagonal elements of $𝑴 𝑫$ are the product of the diagonal elements of $𝑴$ and $𝑫$ which are $1-h _ {i i}$ and $\sigma _ {i}^{2}$, respectively.

Another way to see this is to use (4.27). Note that

$$
    𝔼\left[\widehat{\sigma}^{2} \mid 𝑿\right]=\frac{1}{n} \sum _ {i=1}^{n} 𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right) \sigma^{2}=\left(\frac{n-k}{n}\right) \sigma^{2}
$$

the last equality using Theorem 3.6.

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, together with `Assumption 4.1` and `Assumption 4.2` for (4.30) (note (4.30) only uses $𝔼[𝒆 \mid 𝑿] = 𝟎$ and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = 𝑫$), plus `Assumption 4.3` for $𝔼[\widehat{\sigma}^{2} \mid 𝑿] = \frac{n-k}{n}\sigma^{2}$ (compare the $k = 1$ sample-variance case in `hansen_2022_probabilitystatistics :: Theorem 6.8`). Strict downward bias $\frac{n-k}{n}\sigma^{2} \lt \sigma^{2}$ holds if and only if $\sigma^{2} \gt 0$ and $k \ge 1$ (if $\sigma^{2} = 0$, $\widehat{\sigma}^{2} = 0$ a.s. is unbiased). Under heteroskedasticity (`Assumption 4.2` without `Assumption 4.3`), if $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, taking unconditional expectations of (4.30) gives $𝔼[\widehat{\sigma}^{2}] = \sigma^{2} - n^{-1}\sum _ {i=1}^{n}𝔼[h _ {ii}\sigma^{2}(X _ {i})] = \frac{n-k}{n}\sigma^{2} - n^{-1}\sum _ {i=1}^{n}\mathop{\mathrm{cov}}\nolimits(h _ {ii}, \sigma^{2}(X _ {i}))$, so leverage–heteroskedasticity covariance shifts the bias away from $-\frac{k}{n}\sigma^{2}$.

**Note.** Section 4.11 evaluates a trace and gives a second derivation from the individual residual variances. Section 4.11 Estimation of Error Variance. Source passage: Ch_04/Ch_04.md, lines 683-689; proof lines 664-681, 691-697; manuscript p. 110.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L409-L457)

---

### Definition (4.11 bias-corrected error variance estimator)

**Depends on:** Definition (4.11 moment estimator of error variance)

**Statement.**
Since the bias takes a scale form a classic method to obtain an unbiased estimator is by rescaling. Define

$$
    s^{2}=\frac{1}{n-k} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} . \qquad (4.31)
$$

Consequently, $s^{2}$ is known as the **bias-corrected estimator** for $\sigma^{2}$ and in empirical practice $s^{2}$ is the most widely used estimator for $\sigma^{2}$.

**Note (addendum).** Mathematical completion: Well-posedness of $s^{2} = (n - k)^{-1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2} \ge 0$ requires **strict** degrees-of-freedom positivity $n \gt k \ge 1$ as well as $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (`hansen_2022_probabilitystatistics :: Definition (6.13 bias-corrected variance estimator)`): when $n = k$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $𝑴 = 𝟎$ forces $\widehat{𝒆} = 𝟎$ identically so $s^{2} = 0/0$ is undefined, and no unbiased estimator $g(𝒀, 𝑿)$ of $\sigma^{2}$ exists because $𝔼[𝒀 \mid 𝑿] = 𝑿\beta$ spans all of $ℝ^{n}$ as $\beta$ varies over $ℝ^{n}$ (testing point-mass errors $\sigma^{2} = 0$ forces $g(𝑿\beta, 𝑿) = 0$ for all $\beta \in ℝ^{n}$, i.e. $g(𝒚, 𝑿) \equiv 0$).

**Note.** Section 4.11 Estimation of Error Variance. Source passage: Ch_04/Ch_04.md, lines 699-703, 706-706; manuscript p. 110.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (4.11 unbiasedness of the bias-corrected variance estimator)

**Depends on:** Definition (4.11 bias-corrected error variance estimator), Result (4.11 bias of the residual variance estimator), Assumption 4.3, Result (4.10 conditional moments of residuals), Theorem 3.6

**Regime.** i.i.d. linear regression with finite second moments with conditional homoskedasticity; inherited: Assumptions 4.1–4.3

**Delivers.** conditional and unconditional unbiasedness for the error variance

**Statement.**
By the above calculation $𝔼\left[s^{2} \mid 𝑿\right]=\sigma^{2}$ and $𝔼\left[s^{2}\right]=\sigma^{2}$. Hence the estimator $s^{2}$ is unbiased for $\sigma^{2}$.

**Referenced equations:**

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{e} _ {i} \mid 𝑿\right]=𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]=\left(1-h _ {i i}\right) \sigma^{2} . \qquad (4.27)
$$

**Proof.**
Another way to see this is to use (4.27). Note that

$$
    𝔼\left[\widehat{\sigma}^{2} \mid 𝑿\right]=\frac{1}{n} \sum _ {i=1}^{n} 𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right) \sigma^{2}=\left(\frac{n-k}{n}\right) \sigma^{2}
$$

the last equality using Theorem 3.6.

**Note (addendum).** Mathematical completion: Requires $n \gt k \ge 1$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, and conditional homoskedastic uncorrelatedness $𝔼[𝒆 \mid 𝑿] = 𝟎$, $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ a.s. (implied by `Assumption 4.1`, `Assumption 4.2`, and `Assumption 4.3`; compare `hansen_2022_probabilitystatistics :: Theorem 6.9`). On $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$, $𝔼[s^{2} \mid 𝑿] = \frac{n}{n-k}𝔼[\widehat{\sigma}^{2} \mid 𝑿] = \frac{n}{n-k}\frac{n-k}{n}\sigma^{2} = \sigma^{2}$ a.s.; furthermore, because $s^{2} \ge 0$ is nonnegative, Tonelli's theorem immediately gives $𝔼[s^{2}] = 𝔼[𝔼[s^{2} \mid 𝑿]] = \sigma^{2} \lt \infty$ unconditionally **without** needing any moment or Gaussianity condition on $(𝑿'𝑿)^{-1}$ (in sharp contrast to $𝔼[\widehat{\beta}]$ in `Result (4.7 unconditional OLS moments)`!). Under heteroskedasticity, however, $𝔼[s^{2} \mid 𝑿] = \frac{1}{n-k}\sum _ {i=1}^{n}(1 - h _ {ii})\sigma _ {i}^{2}$ is generally biased unless $\sum _ {i=1}^{n}(h _ {ii} - \frac{k}{n})\sigma _ {i}^{2} = 0$.

**Note.** The author refers to the preceding expectation calculation before applying the rescaling (4.31). Section 4.11 Estimation of Error Variance. Source passage: Ch_04/Ch_04.md, lines 705-705; proof lines 691-697; manuscript p. 110.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L492-L725)

---

[Previous part](part_02.md) · [Next part](part_04.md)
