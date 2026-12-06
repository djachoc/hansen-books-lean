[Econometrics: records](../README.md) / [`ch04`](README.md)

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
