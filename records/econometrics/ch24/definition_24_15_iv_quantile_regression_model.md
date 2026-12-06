[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.15 IV quantile regression model)

**Depends on:** Definition 24.2, Definition (24.4 check function)

**Statement.**
The model is

$$
    \begin{aligned}
    Y & =X^{\prime} \beta _ {\tau}+e \cr
    ℚ _ {\tau}[e \mid Z] & =0
    \end{aligned}
$$

where $X$ and $\beta _ {\tau}$ are $k \times 1, Z$ is ${\ell \times 1}$, amd $\ell \geq k$. The difference with the conventional quantile regression model is that the second equation is conditional on $Z$ rather than $X$.

The assumption on the error implies that $𝔼\left[\psi _ {\tau}(e) \mid Z\right]=0$. This holds by the same derivation as for the quantile regression model. This is a conditional moment equation. It implies the unconditional moment equation ${ }^{5} 𝔼\left[Z \psi _ {\tau}(e)\right]=0$. Written as a function of the observations and parameters

$$
    𝔼\left[Z \psi _ {\tau}\left(Y-X^{\prime} \beta _ {\tau}\right)\right]=0 .
$$

**Note (addendum).** Mathematical completion: Passing from $ℚ _ {\tau}[e \mid Z] = 0$ ($P _ {Z}$-a.s.) to $𝔼[\psi _ {\tau}(e) \mid Z] = 0$ ($P _ {Z}$-a.s.) requires conditional continuity at zero $ℙ[e = 0 \mid Z] = 0$ $P _ {Z}$-a.s., and passing to the unconditional moment equation $𝔼[Z\psi _ {\tau}(Y - X^{\prime}\beta _ {\tau})] = 0$ via `Theorem 2.1` and `Theorem 2.3` requires $𝔼\Vert Z\Vert \lt \infty$ (since $\vert\psi _ {\tau}\vert \le 1 \implies \Vert Z\psi _ {\tau}(e)\Vert \le \Vert Z\Vert \in L^{1}$, with no moment condition needed on $Y$ or $X$). Unlike linear IV (`Chapter 12`), $\ell \ge k$ and $\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}]) = k$ do not suffice for identification because $\beta \mapsto 𝔼[Z\psi _ {\tau}(Y - X^{\prime}\beta)] = \tau 𝔼[Z] - 𝔼[ZF _ {Y \mid X, Z}(X^{\prime}\beta \mid X, Z)]$ is nonlinear: local identification at $\beta _ {\tau}$ requires full column rank $\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}f _ {e \mid X, Z}(0 \mid X, Z)]) = k$ (under bounded conditional density and $𝔼[\Vert Z\Vert\Vert X\Vert] \lt \infty$), while global point identification requires global univalence/injectivity conditions on the conditional distribution map (Chernozhukov and Hansen (2005, Theorem 2); Chernozhukov and Hansen (2006)).

**Note.** Footnote 5 notes that $ℚ _ {\tau}[e \mid Z]=0$ implies $𝔼[\phi(Z)\psi _ {\tau}(e)]=0$ for any function $\phi$, and that the desired transformations are assumed already incorporated into the instrument vector $Z$. Section 24.15 IV Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 613-628; manuscript p. 807.

**Note (references).** (1) Chernozhukov, Victor and Christian B. Hansen (2005): “An IV model of quantile treatment effects,” *Econometrica*, 73, 245-261. · [DOI 10.1111/j.1468-0262.2005.00570.x](https://doi.org/10.1111/j.1468-0262.2005.00570.x) (2) Chernozhukov, Victor and Christian Hansen (2006): “Instrumental quantile regression inference for structural and treatment effect models,” *Journal of Econometrics*, 132, 491-525. · [DOI 10.1016/j.jeconom.2005.02.009](https://doi.org/10.1016/j.jeconom.2005.02.009)
