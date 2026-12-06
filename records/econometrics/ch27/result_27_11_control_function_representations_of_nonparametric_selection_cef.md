[Econometrics: records](../README.md) / [`ch27`](README.md)

### Result (27.11 control function representations of nonparametric selection CEF)

**Depends on:** Definition (27.3 inverse Mills ratio), Definition (27.11 nonparametric selection model and propensity score)

**Regime.** nonparametric selection model Y* = m(X) + e, S = 1{g(Z) + u > 0} with series representations m(X) = X'beta and g(Z) = Z'gamma, (e, u) independent of (X, Z), and normalized u ~ N(0, 1)

**Delivers.** three equivalent control-function representations of E[Y &#124; X, Z, S = 1] in terms of Z'gamma, the propensity score p(Z), and the inverse Mills ratio lambda(Z'gamma)

**Statement.**
The CEF of $Y$ given selection is

$$
    𝔼[Y \mid X, Z, S=1]=X^{\prime} \beta+h _ {1}\left(Z^{\prime} \gamma\right) \qquad (27.8)
$$

where $h _ {1}(x)=𝔼[e \mid u\gt-x]$.

There are two alternative representations of the CEF which are potentially useful.

$$
    𝔼[Y \mid X, Z, S=1]=X^{\prime} \beta+h _ {2}\bigl(p(Z))\bigr) \qquad (27.9)
$$

where $h _ {2}(x)=h _ {1}\left(\Phi^{-1}(x)\right)$.

$$
    𝔼[Y \mid X, Z, S=1]=X^{\prime} \beta+h _ {3}\left(\lambda\left(Z^{\prime} \gamma\right)\right) \qquad (27.10)
$$

where $h _ {3}(x)=h _ {1}\left(\lambda^{-1}(x)\right)$.

**Proof.**
Since $g(Z)=\Phi^{-1}(p(Z))$ we have the representation

$$
    𝔼[Y \mid X, Z, S=1]=X^{\prime} \beta+h _ {2}\bigl(p(Z))\bigr) \qquad (27.9)
$$

where $h _ {2}(x)=h _ {1}\left(\Phi^{-1}(x)\right)$.
Also, because $\lambda(x)$ is invertible we have the representation

$$
    𝔼[Y \mid X, Z, S=1]=X^{\prime} \beta+h _ {3}\left(\lambda\left(Z^{\prime} \gamma\right)\right) \qquad (27.10)
$$

where $h _ {3}(x)=h _ {1}\left(\lambda^{-1}(x)\right)$.

**Note (addendum).** Mathematical completion: (1) *Hypotheses and smooth reparameterizations*: Assume $𝔼\vert e\vert \lt \infty$, $(e, u) \perp (X, Z)$, and $u \sim \mathrm{N}(0, 1)$ (so $ℙ[u \gt -x] = \Phi(x) \in (0, 1)$ for all $x \in ℝ$ and $p(Z) = \Phi(g(Z)) \in (0, 1){}$). Disintegrating on $(X, Z) = (x _ {0}, z _ {0})$ via independence gives $𝔼[Y \mid X = x _ {0}, Z = z _ {0}, S = 1] = m(x _ {0}) + \Phi(g(z _ {0}))^{-1}𝔼[e\mathbb{1}\lbrace u \gt -g(z _ {0})\rbrace] = m(x _ {0}) + h _ {1}(g(z _ {0}))$ with $\vert h _ {1}(x)\vert \le \Phi(x)^{-1}𝔼\vert e\vert \lt \infty$. In (27.9) (where $h _ {2}\bigl(p(Z))\bigr)$ carries a stray closing parenthesis; read $h _ {2}(p(Z)){}$), $\Phi : ℝ \to (0, 1)$ is a smooth strictly increasing bijection with inverse $\Phi^{-1} : (0, 1) \to ℝ$. In (27.10), invertibility of $\lambda : ℝ \to (0, \infty)$ follows from `hansen_2022_probabilitystatistics :: Theorem 5.7`: $\lambda \in C^{\infty}(ℝ)$ satisfies $\lambda'(x) = -\lambda(x)(x + \lambda(x)) \lt 0$ everywhere (hence is strictly decreasing and injective), $\lim _ {x \to +\infty}\lambda(x) = 0$, and $\lambda(x) \gt -x \to +\infty$ as $x \to -\infty$ (since $x + \lambda(x) \gt 0$), so by the Intermediate Value and Inverse Function Theorems $\lambda(ℝ) = (0, \infty)$ and $\lambda^{-1} : (0, \infty) \to ℝ$ is smooth, making $h _ {3} = h _ {1} \circ \lambda^{-1} : (0, \infty) \to ℝ$ well-defined (and exact linear $h _ {3}(v) = \sigma _ {21}v$ under joint normality). (2) *Additive-constant non-identification and exclusion restriction*: In $𝔼[Y \mid X, Z, S = 1] = m(X) + h _ {2}(p(Z))$, for every constant $c \in ℝ$ the shifted pair $(m(X) + c,\thinspace h _ {2}(p(Z)) - c)$ produces the identical selected-sample CEF. Separate nonparametric identification of $m(\cdot)$ up to an additive constant requires an exclusion restriction in $Z$ such that $ℙ[l(X) + b(p(Z)) = 0 \mid S = 1] = 1 \implies l(X)$ is a.s. constant (Das, Newey, and Vella (2003, Theorem 2.1); when $Z = X$, setting $l(X) = -h _ {2}(p(X))$ destroys identification completely), while identifying the intercept under $𝔼[e] = 0$ additionally requires identification at infinity, $\mathop{\mathrm{ess\thinspace sup}}\nolimits p(Z) = 1$, so $\lim _ {p \uparrow 1} h _ {2}(p) = 𝔼[e] = 0$ (Heckman (1990); Andrews and Schafgans (1998)).

**Note.** Equation (27.8) follows directly by conditioning on $S = \mathbb{1}\lbrace Z'\gamma + u \gt 0\rbrace = 1$ under independence of $(e, u)$ from $(X, Z)$, and the reparameterizations (27.9) and (27.10) are derived inline. Equations (27.8)-(27.10) motivate two-step series estimators that regress $Y$ on $X$ and a low-order series expansion in $Z'\widehat{\gamma}$, $\widehat{p} = \Phi(Z'\widehat{\gamma})$, or $\widehat{\lambda} = \lambda(Z'\widehat{\gamma})$ using a first-step binary choice estimator $\widehat{\gamma}$, with GMM or two-step bootstrap inference to account for the generated regressor. Section 27.11 Nonparametric Selection. Source passage: Ch_27/Ch_27.md, lines 499-505, 507-507, 510-514, 517-521; proof lines 508-521; manuscript p. 865-866.

**Note (references).** (1) Andrews, Donald W. K. and Marcia M. A. Schafgans (1998): “Semiparametric estimation of the intercept of a sample selection model,” *Review of Economic Studies*, 65, 497-517. · [DOI 10.1111/1467-937x.00055](https://doi.org/10.1111/1467-937x.00055) (2) Das, Mitali, Whitney K. Newey, and Francis Vella (2003): “Nonparametric estimation of sample selection models,” *The Review of Economic Studies*, 70, 33-58. · [DOI 10.1111/1467-937x.00236](https://doi.org/10.1111/1467-937x.00236) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (4) Heckman, James J. (1990): “Varieties of selection bias,” *American Economic Review*, 80, 313-318. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch27/NormalCensoringAndSelection.lean#L511-L541). Also: [`result_27_11_control_function_representations_nonparametric_normal`](../../../lean/Hansen_METRICS/Ch27/NormalCensoringAndSelection.lean#L575-L612)
