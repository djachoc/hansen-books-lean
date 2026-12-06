[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition 2.8

**Depends on:** Definition (2.30 potential outcomes with covariates), Definition (2.6 conditional density)

**Statement.**
**Definition 2.8** In the model (2.54) the **causal effect** of $D$ on $Y$ is

$$
    C(X, U)=h(1, X, U)-h(0, X, U),
$$

the change in $Y$ due to treatment holding $X$ and $U$ constant.
The **conditional average causal effect** of $D$ on $Y$ conditional on $X=x$ is

$$
    \mathop{\mathrm{ACE}}\nolimits(x)=𝔼[C(X, U) \mid X=x]=\int _ {ℝ^{\ell}} C(x, u) f(u \mid x) d u
$$

where $f(u \mid x)$ is the conditional density of $U$ given $X$.
The **unconditional average causal effect** of $D$ on $Y$ is

$$
    \mathrm{ACE}=𝔼[C(X, U)]=\int \mathop{\mathrm{ACE}}\nolimits(x) f(x) d x
$$

where $f(x)$ is the density of $X$.

**Referenced equations:**

$$
    Y=h(D, X, U) . \qquad (2.54)
$$

**Note (addendum).** Mathematical completion: Generalizing beyond density-bearing $(X, U)$ (so `Definition 2.8` covers discrete covariates and types as in `Example (2.30 conditioning on test scores)`), assume $𝔼\vert C(X, U)\vert \lt \infty$ (sufficiently $𝔼\vert Y(0)\vert \lt \infty$ and $𝔼\vert Y(1)\vert \lt \infty$). Then `Theorem 2.13` defines $\mathrm{ACE}(X) := 𝔼[C(X, U) \mid X] = 𝔼[Y(1) - Y(0) \mid X] \in L^{1}(ℙ)$ uniquely up to $ℙ _ {X}$-null sets for *any* joint distribution of $(X, U)$, and `Theorem 2.1` yields $\mathrm{ACE} = 𝔼[C(X, U)] = 𝔼[\mathrm{ACE}(X)] = \int _ {ℝ^{k}} \mathrm{ACE}(x)\thinspace dℙ _ {X}(x)$ without requiring marginal or conditional Lebesgue densities $f(x), f(u \mid x)$.

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1741-1761; manuscript p. 52.
