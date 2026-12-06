[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.27 NPIV integral equation and ill-posed inverse problem)

**Depends on:** Definition (20.26 NPIV model and series 2SLS estimator)

**Statement.**
To understand how the function $m(x)$ is determined, apply the expectation operator $𝔼[\cdot \mid Z=z]$ to (20.34). We find

$$
    𝔼[Y \mid Z=z]=𝔼[m(X) \mid Z=z]
$$

with the remainder equal to zero because $𝔼[e \mid Z]=0$. We can write this equation as

$$
    \mu(z)=\int m(x) f(x \mid z) d x \qquad (20.37)
$$

where $\mu(z)=𝔼[Y \mid Z=z]$ is the CEF of $Y$ given $Z=z$ and $f(x \mid z)$ is the conditional density of $X$ given $Z$. These two functions are identified ${ }^{8}$ from the joint distribution of $(Y, X, Z)$. This means that the unknown function $m(x)$ is the solution to the **integral equation** (20.37). Conceptually, you can imagine estimating $\mu(z)$ and $f(x \mid z)$ using standard techniques and then finding the solution $m(x)$. In essence, this is how $m(x)$ is defined and is the nonparametric analog of the classical relationship between the structural and reduced forms.

Unfortunately the solution $m(x)$ may not be unique even in situations where a linear IV model is strongly identified. It is related to what is known as the **ill-posed inverse problem**. The latter means that the solution $m(x)$ is not necessarily a continuous function of $\mu(z)$. Identification requires restricting the class of allowable functions $f(x \mid z)$. This is analogous to the linear IV model where identification requires restrictions on the reduced form equations. Specifying and understanding the needed restrictions is more subtle than in the linear case.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =m(X)+e \cr
    𝔼[e \mid Z] & =0
    \end{aligned}
    \qquad (20.34)
$$

**Note (addendum).** Mathematical completion: Formulated in $L^{2}$ Hilbert spaces without requiring a conditional Lebesgue density $f(x \mid z)$ (Darolles, Fan, Florens, and Renault (2011)), assume $𝔼[Y^{2}] \lt \infty$ and define the bounded linear conditional-expectation operator $T : L^{2}(P _ {X}) \to L^{2}(P _ {Z})$ by $(Tg)(Z) := 𝔼[g(X) \mid Z]$ (contractive since $\Vert Tg\Vert _ {L^{2}(P _ {Z})}^{2} = 𝔼[(𝔼[g(X) \mid Z])^{2}] \le 𝔼[g(X)^{2}] = \Vert g\Vert _ {L^{2}(P _ {X})}^{2}$ by conditional Jensen's inequality `Theorem 2.3`). Then $\mu(Z) = 𝔼[Y \mid Z] \in L^{2}(P _ {Z})$ satisfies the Fredholm operator equation of the first kind $Tm = \mu$. Whenever $T$ is compact on infinite-dimensional $L^{2}(P _ {X})$—which holds under Hilbert-Schmidt integrability $\iint \frac{f _ {X,Z}(x, z)^{2}}{f _ {X}(x)f _ {Z}(z)}\thinspace dx\thinspace dz \lt \infty$ (Horowitz (2011, Section 2))—its singular values $\sigma _ {1} \ge \sigma _ {2} \ge \cdots \gt 0$ satisfy $\sigma _ {j} \to 0$ as $j \to \infty$, so the range $\mathop{\mathrm{ran}}\nolimits(T)$ is non-closed and the generalized inverse $T^{-1} : \mathop{\mathrm{ran}}\nolimits(T) \to (\ker T)^{\perp}$ is unbounded in $L^{2}$: small perturbations $\widehat{\mu} - \mu$ in $L^{2}(P _ {Z})$ blow up unless $T^{-1}$ is regularized (here by truncating the series dimension $K = K _ {n} \to \infty$ slowly enough that the sieve ill-posedness factor stays controlled).

**Note.** Derives the Fredholm integral equation of the first kind $\mu(z) = \int m(x) f(x \mid z) d x$ in (20.37) characterizing $m(x)$ from the identified reduced-form objects $\mu(z) = 𝔼[Y \mid Z = z]$ and $f(x \mid z)$, and defines the associated ill-posed inverse problem (discontinuity of the inverse mapping from $\mu$ to $m$). Section 20.27 NPIV Identification. Source passage: Ch_20/Ch_20.md, lines 942-956; manuscript p. 732.

**Note (references).** (1) Darolles, Serge, Yanqin Fan, Jean-Pierre Florens, and Eric Renault (2011): “Nonparametric instrumental regression,” *Econometrica*, 79, 1541-1565. · [DOI 10.3982/ecta6539](https://doi.org/10.3982/ecta6539) (2) Horowitz, Joel (2011): “Applied nonparametric instrumental variables estimation,” *Econometrica*, 79, 347-394. · [DOI 10.3982/ecta8662](https://doi.org/10.3982/ecta8662)
