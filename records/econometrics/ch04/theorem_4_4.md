[Econometrics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.4

**Depends on:** Definition (4.8 homoskedastic vector regression), Definition 4.1, Theorem 4.5, hansen_2022_probabilitystatistics :: Theorem 10.6

**Regime.** Homoskedastic vector regression with full column rank, conditional mean zero and spherical conditional covariance, and an unbiased estimator.

**Delivers.** Lower bound on the conditional covariance of every unbiased estimator.

**Statement.**
**Theorem 4.4 Gauss-Markov**
Take the homoskedastic linear regression model (4.11)-(4.13). If $\widetilde{\beta}$ is an unbiased estimator of $\beta$ then

$$
    \mathop{\mathrm{var}}\nolimits[\tilde{\beta} \mid 𝑿] \geq \sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1} .
$$

**Referenced equations:**

$$
    \begin{aligned}
    𝒀 & =𝑿 \beta+𝒆  \qquad (4.11)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[𝒆 \mid 𝑿] & =0  \qquad (4.12)
    \end{aligned}
$$

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] & =𝑰 _ {n} \sigma^{2} . \qquad (4.13)
    \end{aligned}
$$

**Proof.**
The above derivation imposed the restriction that the estimator $\widetilde{\beta}$ is linear in $𝒀$. The proof of Theorem 4.4 in the general case is considerably more advanced. Here, we provide a simplified sketch of the argument for interested readers, with a complete proof in Section 4.24.

For simplicity, treat the regressors $X$ as fixed, and suppose that $Y$ has a density $f(y)$ with bounded support $𝒴$. Without loss of generality assume that the true coefficient equals $\beta _ {0}=0$.

Since $Y$ has bounded support $𝒴$ there is a set $B \subset ℝ^{m}$ such that $\left\vert y X^{\prime} \beta / \sigma^{2}\right\vert\lt1$ for all $\beta \in B$ and $y \in 𝒴$. For such values of $\beta$, define the auxiliary density function

$$
    f _ {\beta}(y)=f(y)\left(1+y X^{\prime} \beta / \sigma^{2}\right) . \qquad (4.15)
$$

Under the assumptions, $0 \leq f _ {\beta}(y) \leq 2 f(y), f _ {\beta}(y)$ has support $𝒴$, and $\int _ {𝒴} f _ {\beta}(y) d y=1$. To see the later, observe that $\int _ {𝒴} y f(y) d y=X^{\prime} \beta _ {0}=0$ under the normalization $\beta _ {0}=0$, and thus

$$
    \int _ {𝒴} f _ {\beta}(y) d y=\int _ {𝒴} f(y) d y+\int _ {𝒴} f(y) y d y X^{\prime} \beta / \sigma^{2}=1
$$

because $\int _ {𝒴} f(y) d y=1$. Thus $f _ {\beta}$ is a parametric family of density functions. Evaluated at $\beta _ {0}$ we see that $f _ {0}=f$, which means that $f _ {\beta}$ is a correctly-specified parametric family with true parameter value $\beta _ {0}=0$.

To illustrate, take the case $X=1$. Figure 4.1 displays an example density $f(y)=(3 / 4)\left(1-y^{2}\right)$ on [-1, 1] with auxiliary density $f _ {\beta}(y)=f(y)(1+y)$. We can see how the auxiliary density is a tilted version of the original density $f(y)$.

*[Figure 4.1: image not reproduced; see manuscript p. 106.]*
Figure 4.1: Original and Auxiliary Density

Let $𝔼 _ {\beta}$ denote expectation with respect to the auxiliary distribution. Since $\int _ {𝒴} y f(y) d y=0$ and $\int _ {𝒴} y^{2} f(y) d y=$ $\sigma^{2}$, we find

$$
    𝔼 _ {\beta}[Y]=\int _ {𝒴} y f _ {\beta}(y) d y=\int _ {𝒴} y f(y) d y+\int _ {𝒴} y^{2} f(y) d y X^{\prime} \beta / \sigma^{2}=X^{\prime} \beta .
$$

This shows that $f _ {\beta}$ is a regression model with regression coefficient $\beta$.

In Figure 4.1, the means of the two densities are indicated by the arrows to the x-axis. In this example we can see how the auxiliary density has a larger expected value, because the density has been tilted to the right.

The parametric family $f _ {\beta}$ over $\beta \in B$ has the following properties: its expectation is $X^{\prime} \beta$, its variance is finite, the true value $\beta _ {0}$ lies in the interior of $B$, and the support of the distribution does not depend on $\beta$.

The likelihood score of the auxiliary density function for an observation, using the fact that $Y _ {i}=e _ {i}$, is

$$
    S _ {i}=\left.\frac{\partial}{\partial \beta}\left(\log f _ {\beta}\left(Y _ {i}\right)\right)\right\vert _ {\beta=0}=\left.\frac{\partial}{\partial \beta}\left(\log f\left(e _ {i}\right)+\log \left(1+e _ {i} X _ {i}^{\prime} \beta / \sigma^{2}\right)\right)\right\vert _ {\beta=0}=X _ {i} e _ {i} / \sigma^{2} . \qquad (4.16)
$$

Therefore the information matrix is

$$
    ℐ=\sum _ {i=1}^{n} 𝔼\left[S _ {i} S _ {i}^{\prime}\right]=\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} 𝔼\left[e _ {i}^{2}\right] / \sigma^{4}=\left(𝑿^{\prime} 𝑿\right) / \sigma^{2} .
$$

By assumption, $\widetilde{\beta}$ is unbiased. The Cramér-Rao lower bound states that

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\beta}] \geq ℐ^{-1}=\sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1} .
$$

This is the variance lower bound, completing the proof of Theorem 4.4.

The above argument is rather tricky. At its core is the observation that the model $f _ {\beta}$ is a submodel of the set of all linear regression models. The Cramér-Rao bound over any regular parametric submodel is a lower bound on the variance of any unbiased estimator. This means that the Cramér-Rao bound over $f _ {\beta}$ is a lower bound for unbiased estimation of the regression coefficient. The model $f _ {\beta}$ was selected judiciously so that its Cramér-Rao bound equals the variance of the least squares estimator, and this is sufficient to establish the bound.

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

**Note (addendum).** Mathematical completion (exact unbiasedness class, counterexample under homoskedastic-only unbiasedness, and complete Radon–Nikodym proof): Two critical refinements are required to formalize `Theorem 4.4` in Lean 4 (Hansen (2022, Theorem 1); Pötscher and Preinerstorfer (2022)). (1) *Exact unbiasedness class*: Fix a realization of $𝑿 \in ℝ^{n \times k}$ with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ ($n \ge k \ge 1$) and $\sigma^{2} \in (0, \infty)$ (at $\sigma^{2} = 0$, $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] \ge 𝟎$ is trivial). For non-linear estimators $\widetilde{\beta}(𝒀, 𝑿)$, "unbiased estimator of $\beta$" **must** mean conditional unbiasedness $𝔼 _ {P}[\widetilde{\beta}(𝒀, 𝑿) \mid 𝑿] = \beta(P)$ across the **unrestricted finite-variance linear CEF family** $𝒫 _ {\mathrm{CEF}}(𝑿) := \lbrace P \text{ on } ℝ^{n} : \exists \beta \in ℝ^{k},\thinspace 𝔼 _ {P}[𝒀] = 𝑿\beta,\thinspace 𝔼 _ {P}\Vert 𝒀\Vert^{2} \lt \infty\rbrace$ (which OLS satisfies by `Theorem 4.1`), while homoskedasticity (4.13) ($\mathop{\mathrm{var}}\nolimits _ {P _ {0}}[𝒀] = \sigma^{2}𝑰 _ {n}$) is imposed at the **evaluation law** $P _ {0}$! If unbiasedness is instead required only over the *homoskedastic* family $𝒫 _ {\mathrm{hom}}(𝑿) := \lbrace P : 𝔼 _ {P}[𝒀] = 𝑿\beta,\thinspace \mathop{\mathrm{var}}\nolimits _ {P}[𝒀] = s^{2}𝑰 _ {n}\rbrace$, the theorem is **false** even for i.i.d. errors: for $n = 3, k = 1, 𝑿 = (1, 2, 0)'$, $Z(𝒀) := \frac{1}{5}(2Y _ {1} - Y _ {2})^{2} - Y _ {3}^{2} = \frac{1}{5}(2e _ {1} - e _ {2})^{2} - e _ {3}^{2}$ satisfies $𝔼 _ {P}[Z(𝒀)] = \frac{5}{5}s^{2} - s^{2} = 0$ for *every* $P \in 𝒫 _ {\mathrm{hom}}(𝑿)$, so $\widetilde{\beta} _ {c} := \widehat{\beta} _ {\mathrm{ols}} - cZ(𝒀)$ is unbiased across all of $𝒫 _ {\mathrm{hom}}(𝑿)$, yet at any skewed i.i.d. law $P _ {0}$ with $\mu _ {3} = 𝔼[e _ {i}^{3}] \ne 0$ and $𝔼[e _ {i}^{4}] \lt \infty$ (e.g. centered $\mathrm{Exp}(1){}$), $\mathop{\mathrm{cov}}\nolimits _ {P _ {0}}(\widehat{\beta} _ {\mathrm{ols}}, Z) = \frac{6}{25}\mu _ {3} \ne 0$ and choosing $c = \frac{6\mu _ {3}}{25\mathop{\mathrm{var}}\nolimits _ {P _ {0}}[Z]}$ gives $\mathop{\mathrm{var}}\nolimits _ {P _ {0}}[\widetilde{\beta} _ {c}] \lt \frac{\sigma^{2}}{5} = \sigma^{2}(𝑿'𝑿)^{-1}$! (2) *Complete measure-theoretic proof repairing the unbounded-*$\psi _ {c}$ *defect in Section 4.24*: Specialize the repaired proof of `Theorem 4.5` to $\Sigma = 𝑰 _ {n}$: let $P _ {0} \in 𝒫 _ {\mathrm{CEF}}(𝑿)$ satisfy $𝔼 _ {P _ {0}}[𝒀] = 𝑿\beta _ {0}$ and $\mathop{\mathrm{var}}\nolimits _ {P _ {0}}[𝒀] = \sigma^{2}𝑰 _ {n}$ ($\sigma^{2} \gt 0$), and assume $𝔼 _ {P _ {0}}\Vert\widetilde{\beta}(𝒀)\Vert^{2} \lt \infty$. Truncating the **full Euclidean norm** $\Vert 𝒆(𝒚)\Vert \le c$ where $𝒆(𝒚) := 𝒚 - 𝑿\beta _ {0}$ (rather than $\vert 𝑿'𝒚\vert \le c$), set $\boldsymbol{\psi} _ {c}(𝒚) := 𝒆(𝒚)\mathbb{1}\lbrace\Vert 𝒆(𝒚)\Vert \le c\rbrace - 𝔼 _ {P _ {0}}[𝒆(𝒀)\mathbb{1}\lbrace\Vert 𝒆(𝒀)\Vert \le c\rbrace]$, which genuinely satisfies $\Vert\boldsymbol{\psi} _ {c}(𝒚)\Vert \le 2c$ for all $𝒚 \in ℝ^{n}$, $𝔼 _ {P _ {0}}[\boldsymbol{\psi} _ {c}(𝒀)] = 𝟎$, and $\Sigma _ {c} := 𝔼 _ {P _ {0}}[𝒆(𝒀)\boldsymbol{\psi} _ {c}(𝒀)'] = 𝔼 _ {P _ {0}}[𝒆(𝒀)𝒆(𝒀)'\mathbb{1}\lbrace\Vert 𝒆(𝒀)\Vert \le c\rbrace] \to \sigma^{2}𝑰 _ {n} \gt 𝟎$ as $c \to \infty$ by Dominated Convergence. For all $c \ge c _ {0}$ with $\Sigma _ {c} \gt 𝟎$ and all $\delta \in ℝ^{k}$ with $\Vert\delta\Vert \le r _ {c} := \bigl(4c(\Vert\Sigma _ {c}^{-1}𝑿\Vert _ {\mathrm{op}} + 1)\bigr)^{-1}$, $\vert\boldsymbol{\psi} _ {c}(𝒚)'\Sigma _ {c}^{-1}𝑿\delta\vert \lt 1/2$, so $dP _ {c,\delta}(𝒚) := (1 + \boldsymbol{\psi} _ {c}(𝒚)'\Sigma _ {c}^{-1}𝑿\delta)\thinspace dP _ {0}(𝒚)$ defines $P _ {c,\delta} \in 𝒫 _ {\mathrm{CEF}}(𝑿)$ (without needing any Lebesgue density $f$) with $𝔼 _ {P _ {c,\delta}}[𝒀] = 𝑿(\beta _ {0} + \delta)$ and $𝔼 _ {P _ {c,\delta}}\Vert 𝒀\Vert^{2} \le \frac{3}{2}𝔼 _ {P _ {0}}\Vert 𝒀\Vert^{2} \lt \infty$. Unbiasedness of $\widetilde{\beta}$ at $P _ {c,\delta}$ yields the exact linear identity $\delta = 𝔼 _ {P _ {c,\delta}}[\widetilde{\beta}(𝒀)] - \beta _ {0} = 𝔼 _ {P _ {0}}[(\widetilde{\beta}(𝒀) - \beta _ {0})\boldsymbol{\psi} _ {c}(𝒀)']\Sigma _ {c}^{-1}𝑿\delta$ for all $\Vert\delta\Vert \le r _ {c}$ (bypassing differentiation under the integral sign in `hansen_2022_probabilitystatistics :: Theorem 10.6`), forcing $𝔼 _ {P _ {0}}[(\widetilde{\beta}(𝒀) - \beta _ {0})\boldsymbol{\psi} _ {c}(𝒀)']\Sigma _ {c}^{-1}𝑿 = 𝑰 _ {k}$. Letting $c \to \infty$, $\boldsymbol{\psi} _ {c}(𝒀) \to 𝒆(𝒀)$ in $L^{2}(P _ {0})$ and $\Sigma _ {c}^{-1} \to \sigma^{-2}𝑰 _ {n}$ give $\mathop{\mathrm{cov}}\nolimits _ {P _ {0}}(\widetilde{\beta}, \widehat{\beta} _ {\mathrm{ols}}) = \sigma^{-2}𝔼 _ {P _ {0}}[(\widetilde{\beta} - \beta _ {0})𝒆(𝒀)']𝑿(𝑿'𝑿)^{-1}\sigma^{2} = \sigma^{2}(𝑿'𝑿)^{-1} = \mathop{\mathrm{var}}\nolimits _ {P _ {0}}[\widehat{\beta} _ {\mathrm{ols}}]$, whence $\mathop{\mathrm{var}}\nolimits _ {P _ {0}}[\widetilde{\beta}] = \sigma^{2}(𝑿'𝑿)^{-1} + \mathop{\mathrm{var}}\nolimits _ {P _ {0}}[\widetilde{\beta} - \widehat{\beta} _ {\mathrm{ols}}] \ge \sigma^{2}(𝑿'𝑿)^{-1}$, with equality iff $\widetilde{\beta} = \widehat{\beta} _ {\mathrm{ols}}$ $P _ {0}$-a.s.

**Note.** Section 4.8 first sketches the argument for fixed regressors and bounded support, with Figure 4.1 as an illustration. Section 4.24 then proves the general bound jointly with Theorem 4.5. Section 4.8 Gauss-Markov Theorem. Source passage: Ch_04/Ch_04.md, lines 366-371; proof lines 413-468, 1629-1744; manuscript p. 105.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Hansen, Bruce E. (2022): “A modern Gauss-Markov theorem,” *Econometrica*, 90, 1283-1294. · [DOI 10.3982/ecta19255](https://doi.org/10.3982/ecta19255) (3) Newey, Whitney K. (1990): “Semiparametric efficiency bounds,” *Journal of Applied Econometrics*, 5, 99-135. · [DOI 10.1002/jae.3950050202](https://doi.org/10.1002/jae.3950050202) (4) Pötscher, Benedikt M. and David Preinerstorfer (2022): “A modern Gauss-Markov theorem? Really?” arXiv preprint 2203.01425. · [DOI 10.48550/arXiv.2203.01425](https://doi.org/10.48550/arXiv.2203.01425)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L5968-L5988). Also: [`theorem_4_4_eq_iff`](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L5990-L6011)
