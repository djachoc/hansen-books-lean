[Econometrics: records](../README.md) / [`ch26`](README.md)

### Theorem 26.3

**Depends on:** Definition (26.8 simple multinomial probit and MLE), Theorem 26.1

**Regime.** Simple multinomial probit (26.16) or simple conditional multinomial probit (26.17) with varepsilon_j i.i.d. N(0, 1) given (W, X); no moment condition.

**Delivers.** One-dimensional Gaussian integral representation (26.18) for the response probabilities P_j(W, X).

**Statement.**
**Theorem 26.3** In the simple multinomial probit and simple conditional multinomial probit models the response probabilities equal

$$
    P _ {j}(W, X)=\int _ {-\infty}^{\infty} \prod _ {\ell \neq j} \Phi\left(W^{\prime}\left(\beta _ {j}-\beta _ {\ell}\right)+\left(X _ {j}-X _ {\ell}\right)^{\prime} \gamma+v\right) \phi(v) d v \qquad (26.18)
$$

where $\Phi(v)$ and $\phi(v)$ are the normal distribution and density functions.

**Referenced equations:**

$$
    U _ {j}^{\ast}=W^{\prime} \beta _ {j}+\varepsilon _ {j} \qquad (26.16)
$$

$$
    U _ {j}^{\ast}=W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma+\varepsilon _ {j} \qquad (26.17)
$$

$$
    ℙ[Y=j]=\int _ {-\infty}^{\infty} F _ {j}\left(\varepsilon _ {j}+\mu _ {j 1}, \ldots, \varepsilon _ {j}+\mu _ {j J}\right) d \varepsilon _ {j} . \qquad (26.27)
$$

**Proof.**
We follow the proof of Theorem 26.1 through (26.27), where in this case $\mu _ {j \ell}=$ $X^{\prime}\left(\beta _ {j}-\beta _ {\ell}\right)+\left(Z _ {j}-Z _ {\ell}\right)^{\prime} \gamma$ and

$$
    F _ {j}\left(\varepsilon _ {1}, \ldots, \varepsilon _ {J}\right)=\frac{\partial}{\partial \varepsilon _ {j}} F\left(\varepsilon _ {1}, \ldots, \varepsilon _ {J}\right)=\prod _ {\ell \neq j} \Phi\left(\mu _ {j \ell}+\varepsilon _ {j}\right) \phi\left(\varepsilon _ {j}\right)
$$

Thus

$$
    ℙ[Y=j]=\int _ {-\infty}^{\infty} \prod _ {\ell \neq j} \Phi\left(\mu _ {j \ell}+v\right) \phi(v) d v
$$

as claimed.

**Note (printed slip).** The proof defines mu\_{j ell} = X'(beta_j - beta_ell) + (Z_j - Z_ell)'gamma; in the notation of Section 26.8 and Theorem 26.3, read W'(beta_j - beta_ell) + (X_j - X_ell)'gamma.

**Note (printed slip).** The first display of the proof prints (partial / partial varepsilon_j) F(varepsilon_1, ..., varepsilon_J) = prod\_{ell != j} Phi(mu\_{j ell} + varepsilon_j) phi(varepsilon_j); at (varepsilon_1, ..., varepsilon_J) the partial derivative is prod\_{ell != j} Phi(varepsilon_ell) phi(varepsilon_j), which becomes prod\_{ell != j} Phi(mu\_{j ell} + varepsilon_j) phi(varepsilon_j) after evaluating at varepsilon_ell = varepsilon_j + mu\_{j ell} in (26.27).

**Note (addendum).** Mathematical completion: Assume $(\varepsilon _ {1}, \dots, \varepsilon _ {J}) \mid (W, X) \sim \mathrm{N}(0, I _ {J})$ and define $\mu _ {j\ell} := W'(\beta _ {j} - \beta _ {\ell}) + (X _ {j} - X _ {\ell})'\gamma$ ($\ell \ne j$; set $X _ {\ell} = 0$ for (26.16)). Because $(\varepsilon _ {1}, \dots, \varepsilon _ {J}) \mid (W, X)$ has a Lebesgue density on $ℝ^{J}$, ties $\lbrace U _ {j}^{\ast} = U _ {\ell}^{\ast}\rbrace = \lbrace\varepsilon _ {\ell} - \varepsilon _ {j} = \mu _ {j\ell}\rbrace$ ($\ell \ne j$) have conditional probability zero, so $ℙ[Y = j \mid W, X] = ℙ[\bigcap _ {\ell \ne j}\lbrace\varepsilon _ {\ell} \le \mu _ {j\ell} + \varepsilon _ {j}\rbrace \mid W, X]$. Conditioning further on $\varepsilon _ {j} = v$ and applying the Law of Iterated Expectations (`Theorem 2.1`) / Fubini's theorem directly—without requiring $J$-dimensional differentiation of $F$—mutual conditional independence of $\varepsilon _ {1}, \dots, \varepsilon _ {J}$ given $(W, X)$ implies $(\varepsilon _ {\ell}) _ {\ell \ne j} \mid (W, X, \varepsilon _ {j} = v) \sim \prod _ {\ell \ne j}\mathrm{N}(0, 1)$, hence $ℙ[\bigcap _ {\ell \ne j}\lbrace\varepsilon _ {\ell} \le \mu _ {j\ell} + \varepsilon _ {j}\rbrace \mid W, X, \varepsilon _ {j} = v] = \prod _ {\ell \ne j}\Phi(\mu _ {j\ell} + v)$, and integrating against $\varepsilon _ {j} \mid (W, X) \sim \mathrm{N}(0, 1)$ gives (26.18). Since $0 \lt \prod _ {\ell \ne j}\Phi(\mu _ {j\ell} + v) \lt 1$ for all $v \in ℝ$ and all derivatives of $\Phi$ are uniformly bounded on $ℝ$, $P _ {j}(W, X) \in (0, 1)$ is $C^{\infty}$ in $(\beta, \gamma)$ by Dominated Convergence, and substituting $v = \sqrt{2}\thinspace t$ ($\phi(v)\thinspace dv = \pi^{-1/2}e^{-t^{2}}\thinspace dt$) puts (26.18) directly in Gauss–Hermite quadrature form.

**Note.** Section 26.8 Simple Multinomial Probit. Source passage: Ch_26/Ch_26.md, lines 417-423; proof lines 771-783; manuscript p. 842.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/MultinomialProbit.lean#L75-L82)
