[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.7 quantile regression error density)

**Depends on:** Definition (24.4 best linear quantile predictor)

**Statement.**
Let $\beta _ {\tau}$ be defined in (24.16), $e=Y-X^{\prime} \beta _ {\tau}$, and $f _ {\tau}(e \mid x)$ denote the conditional density of $e$ given $X=x$.

**Referenced equations:**

$$
    \beta _ {\tau} \stackrel{\text { def }}{=} \underset{b}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left[\rho _ {\tau}\left(Y-X^{\prime} b\right)\right] . \qquad (24.16)
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $\beta _ {\tau} \in ℝ^{k}$ solving (24.16) to exist and the regular conditional distribution of $e = Y - X^{\prime}\beta _ {\tau}$ given $X = x$ to be absolutely continuous with respect to Lebesgue measure on $ℝ$ for $P _ {X}$-a.e. $x$, with a jointly Borel-measurable density $(u, x) \mapsto f _ {\tau}(u \mid x)$. Crucially, because a Radon–Nikodym density in $u$ is determined only up to Lebesgue-null sets while ${\lbrace0\rbrace}$ has Lebesgue measure zero, evaluating $f _ {\tau}(0 \mid X)$ in (24.18) requires $u \mapsto f _ {\tau}(u \mid x)$ to be continuous at $u = 0$ (or $u \mapsto F _ {\tau}(u \mid x)$ to be differentiable at $u = 0$ with derivative $f _ {\tau}(0 \mid x){}$) for $P _ {X}$-a.e. $x$ so $f _ {\tau}(0 \mid X)$ is uniquely pinned down.

**Note.** Section 24.7 Asymptotic Distribution. Source passage: Ch_24/Ch_24.md, lines 318-318; manuscript p. 798.
