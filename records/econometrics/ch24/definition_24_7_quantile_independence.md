[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.7 quantile independence)

**Depends on:** Definition (24.7 quantile regression error density)

**Statement.**
A technical condition is (24.18) which is used to establish uniqueness of the coefficient $\beta _ {\tau}$. One sufficient condition for (24.18) occurs when the conditional density $f _ {\tau}(e \mid x)$ doesn't depend on $x$ at $e=0$, thus $f _ {\tau}(0 \mid x)=f _ {\tau}(e)$ and

$$
    𝑸 _ {\tau}=𝔼\left[X X^{\prime}\right] f _ {\tau}(0) . \qquad (24.19)
$$

In this context, (24.18) holds if $𝔼\left[X X^{\prime}\right]\gt0$ and $f _ {\tau}(0)\gt0$. The assumption that $f _ {\tau}(e \mid x)$ doesn't depend on $x$ at $e=0$ (we call this **quantile independence**) is a traditional assumption in the early median regression/quantile regression literature, but does not make sense outside the narrow context where $e$ is independent of $X$. Thus we should avoid (24.19) whenever possible, and if not view it as a convenient simplification rather than a literal truth. The assumption that $f _ {\tau}(0)\gt0$ means that there are a non-trivial set of observations for which the error $e$ is near zero, or equivalently for which $Y$ is close to $X^{\prime} \beta _ {\tau}$. These are the observations which provide the decisive information to pin down $\beta _ {\tau}$.

**Referenced equations:**

$$
    𝑸 _ {\tau} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} f _ {\tau}(0 \mid X)\right]\gt0 \qquad (24.18)
$$

**Note (printed slip).** The sentence preceding (24.19) prints $\text{"}f _ {\tau}(0 \mid x)=f _ {\tau}(e)$"; read $\text{"}f _ {\tau}(0 \mid x)=f _ {\tau}(0)$".

**Note (addendum).** Mathematical completion: Under bounded continuous conditional density $f _ {\tau}(u \mid x)$ with $f _ {\tau}(0 \mid x) = c _ {0}$ for $P _ {X}$-a.e. $x$, Tonelli's theorem gives the marginal error density $f _ {\tau}(u) = 𝔼[f _ {\tau}(u \mid X)]$, so $f _ {\tau}(0) = 𝔼[f _ {\tau}(0 \mid X)] = c _ {0} = f _ {\tau}(0 \mid X)$ $P _ {X}$-a.s., and under $𝔼\Vert X\Vert^{2} \lt \infty$ linearity of expectation yields (24.19). For the weaker bounded-truncation sufficient condition in the following paragraph, assume explicitly $ℙ[X \in 𝒳] \gt 0$ alongside $𝔼[XX^{\prime} \mid X \in 𝒳] \gt 0$ and $f _ {\tau}(0 \mid x) \ge c \gt 0$ on $𝒳$: since $f _ {\tau}(0 \mid X) \ge 0$ a.s., for every $a \in ℝ^{k} \setminus \lbrace0\rbrace$ we have $a^{\prime}𝑸 _ {\tau}a \ge 𝔼[(a^{\prime}X)^{2}f _ {\tau}(0 \mid X)\mathbb{1}\lbrace X \in 𝒳\rbrace] \ge c\thinspace ℙ[X \in 𝒳]\thinspace a^{\prime}𝔼[XX^{\prime} \mid X \in 𝒳]a \gt 0$, proving $𝑸 _ {\tau} \gt 0$.

**Note.** Section 24.7 Asymptotic Distribution. Source passage: Ch_24/Ch_24.md, lines 333-339; manuscript p. 798.
