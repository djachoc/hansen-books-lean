[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition 2.7

**Depends on:** Definition 2.6, Definition (2.30 potential outcomes model)

**Statement.**
**Definition 2.7** In the model (2.52) the **average causal effect** of $D$ on $Y$ is

$$
    \mathrm{ACE}=𝔼[C(U)]=\int _ {ℝ^{\ell}} C(u) f(u) d u
$$

where $f(u)$ is the density of $U$.

**Referenced equations:**

$$
    Y=h(D, U) \qquad (2.52)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\mathrm{ACE} = 𝔼[C(U)] \in ℝ$ requires only $𝔼\vert C(U)\vert \lt \infty$ (sufficiently $𝔼\vert Y(0)\vert \lt \infty$ and $𝔼\vert Y(1)\vert \lt \infty$, under which linearity gives $\mathrm{ACE} = 𝔼[Y(1)] - 𝔼[Y(0)]$) and does *not* require $U$ to admit a Lebesgue density $f(u)$ on $ℝ^{\ell}$ (for example, in the Jennifer-and-George population immediately below, $U$ has a two-point discrete distribution): for any probability law $ℙ _ {U}$ on $(ℝ^{\ell}, ℬ(ℝ^{\ell}))$, $\mathrm{ACE} = \int _ {\Omega} (Y(1) - Y(0))\thinspace dℙ = \int _ {ℝ^{\ell}} C(u)\thinspace dℙ _ {U}(u)$.

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1697-1703; manuscript p. 50.
