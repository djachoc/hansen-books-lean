[Econometrics: records](../README.md) / [`ch29`](README.md)

### Procedure (29.20 double-selection Lasso estimator)

**Depends on:** Definition (29.8 Lasso estimator), Definition (29.20 high-dimensional treatment model and auxiliary reduced forms)

**Statement.**
The double-selection estimator as recommended by Belloni, Chernozhukov, and Hansen (2014b) is:

1. Estimate (29.23) by Lasso. Let $X _ {1}$ be the selected variables from $X$.
2. Estimate (29.24) by Lasso. Let $X _ {2}$ be the selected variables from $X$.
3. Let $\widetilde{X}=X _ {1} \cup X _ {2}$ be the union of the variables in $X _ {1}$ and $X _ {2}$.
4. Regress $Y$ on $(D, \widetilde{X})$ to obtain the double-selection coefficient estimate $\widehat{\theta} _ {\mathrm{DS}}$.
5. Calculate a conventional (heteroskedastic) standard error for $\widehat{\theta} _ {\mathrm{DS}}$.

**Referenced equations:**

$$
    \begin{aligned}
    D & =X^{\prime} \gamma+V  \qquad (29.23)\cr
    𝔼[V \mid X] & =0 .
    \end{aligned}
$$

$$
    \begin{aligned}
    Y & =X^{\prime} \eta+U  \qquad (29.24)\cr
    𝔼[U \mid X] & =0
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Let $\widehat{S} _ {1} := \mathop{\mathrm{supp}}\nolimits(\widehat{\gamma} _ {\mathrm{Lasso}})$, $\widehat{S} _ {2} := \mathop{\mathrm{supp}}\nolimits(\widehat{\eta} _ {\mathrm{Lasso}})$, and $\widehat{S} := \widehat{S} _ {1} \cup \widehat{S} _ {2}$ ($\widetilde{𝑿} = 𝑿 _ {\widehat{S}}$). Step 4 is uniquely defined whenever $[D, \widetilde{X}]$ has full column rank $1 + \vert\widehat{S}\vert \le n$; more generally, defining the orthogonal residual projection $𝑴 _ {\widehat{S}} := 𝑰 _ {n} - \widetilde{𝑿}\widetilde{𝑿}^{\dagger}$, Frisch–Waugh–Lovell (`Theorem 3.4`) gives $\widehat{\theta} _ {\mathrm{DS}} = (𝑫^{\prime}𝑴 _ {\widehat{S}}𝑫)^{-1}(𝑫^{\prime}𝑴 _ {\widehat{S}}𝒀)$ whenever $𝑴 _ {\widehat{S}}𝑫 \ne 𝟎$. Substituting $𝒀 = 𝑫\theta + 𝑿\beta + 𝒆$ and $𝑫 = 𝑿\gamma + 𝑽$ yields $\sqrt{n}(\widehat{\theta} _ {\mathrm{DS}} - \theta) = (n^{-1}𝑫^{\prime}𝑴 _ {\widehat{S}}𝑫)^{-1}\bigl(n^{-1/2}𝑽^{\prime}𝒆 - n^{-1/2}𝑽^{\prime}𝑷 _ {\widehat{S}}𝒆 + n^{-1/2}(𝑴 _ {\widehat{S}}𝑿\gamma)^{\prime}𝒆 + n^{-1/2}𝑽^{\prime}(𝑴 _ {\widehat{S}}𝑿\beta) + n^{-1/2}(𝑴 _ {\widehat{S}}𝑿\gamma)^{\prime}(𝑴 _ {\widehat{S}}𝑿\beta)\bigr)$. Because $\widehat{S} _ {1} \subseteq \widehat{S}$ and $\widehat{S} _ {2} \subseteq \widehat{S}$, orthogonal-projection monotonicity guarantees both $\Vert 𝑴 _ {\widehat{S}}𝑿\gamma\Vert _ {2} \le \Vert 𝑴 _ {\widehat{S} _ {1}}𝑿\gamma\Vert _ {2} \le \Vert 𝑿(\widehat{\gamma} - \gamma)\Vert _ {2}$ and $\Vert 𝑴 _ {\widehat{S}}𝑿\beta\Vert _ {2} = \Vert 𝑴 _ {\widehat{S}}𝑿(\eta - \gamma\theta)\Vert _ {2} \le \Vert 𝑿(\widehat{\eta} - \eta)\Vert _ {2} + \vert\theta\vert\thinspace\Vert 𝑿(\widehat{\gamma} - \gamma)\Vert _ {2}$. Under approximate sparsity of (29.22)–(29.23), Sparse Eigenvalues (giving $\vert\widehat{S}\vert = O _ {p}(s)$ with $s := s _ {\beta} + s _ {\gamma}$), $𝔼[V^{2}] \ge c \gt 0$, heteroskedastic Lasso penalty loadings, and $s^{2}(\log(p \vee n))^{2}/n \to 0$ (or $s\log(p \vee n)/\sqrt{n} \to 0$ in the exact-sparsity Gaussian setting), Belloni, Chernozhukov, and Hansen (2014b, Theorem 1) prove $n^{-1/2}\vert(𝑴 _ {\widehat{S}}𝑿\gamma)^{\prime}(𝑴 _ {\widehat{S}}𝑿\beta)\vert = O _ {p}(s(\log p)/\sqrt{n}) = o _ {p}(1)$ and $\vert n^{-1/2}𝑽^{\prime}𝑷 _ {\widehat{S}}𝒆\vert \le \vert\widehat{S}\vert\thinspace\Vert n^{-1/2}𝑿^{\prime}(𝑽 \odot 𝒆)\Vert _ {\infty}/\lambda _ {\min}(𝑸 _ {\widehat{S}}) = O _ {p}(s(\log p)/\sqrt{n}) = o _ {p}(1)$, delivering $\sqrt{n}(\widehat{\theta} _ {\mathrm{DS}} - \theta) \xrightarrow{d} \mathrm{N}(0, (𝔼[V^{2}])^{-2}𝔼[V^{2}e^{2}])$ uniformly over approximately sparse laws.

**Note.** Belloni, Chernozhukov, and Hansen (2014b) establish asymptotic normality of $\widehat{\theta} _ {\mathrm{DS}}$ and its heteroskedasticity-robust t-ratio under approximate sparsity of (29.22) and (29.23). Section 29.20 Double Selection Lasso. Source passage: Ch_29/Ch_29.md, lines 806-812; manuscript p. 946.

**Note (references).** (1) Belloni, Alexandre, Victor Chernozhukov, and Christian B. Hansen (2014b): “Inference on treatment effects after selection among high-dimensional controls,” *Review of Economic Studies*, 81, 608-650. · [DOI 10.1093/restud/rdt044](https://doi.org/10.1093/restud/rdt044)
