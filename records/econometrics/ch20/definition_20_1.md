[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition 20.1

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
**Definition 20.1** The **projection approximation error** is

$$
    r _ {K}(x)=m(x)-X _ {K}(x)^{\prime} \beta _ {K} \qquad (20.12)
$$

where the coefficient $\beta _ {K}$ is the projection coefficient (20.3). The realized projection approximation error is $r _ {K}=r _ {K}(X)$. The expected squared projection error is

$$
    \delta _ {K}^{2}=𝔼\left[r _ {K}^{2}\right] . \qquad (20.13)
$$

**Referenced equations:**

$$
    \beta _ {K}=𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} Y\right]=𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} m(X)\right] . \qquad (20.3)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\delta _ {K} = (𝔼[r _ {K}(X)^{2}])^{1/2}$ requires $m \in L^{2}(P _ {X})$ ($𝔼[m(X)^{2}] \lt \infty$), $𝔼\Vert X _ {K}\Vert _ {2}^{2} \lt \infty$, and $𝑸 _ {K} \gt 0$ (though as the $L^{2}(P _ {X})$ Hilbert-space distance $\delta _ {K} = \inf _ {\beta \in ℝ^{K}}(𝔼[(m(X) - X _ {K}^{\prime}\beta)^{2}])^{1/2}$, $\delta _ {K}$ remains uniquely defined even if $𝑸 _ {K}$ is singular, and equals $(𝔼[m(X)^{2}] - \beta _ {K}^{\prime}𝑸 _ {K}\beta _ {K})^{1/2}$ by Pythagoras's theorem in `Result (2.18 projection error orthogonality)`). Notice that in (20.12) the integral runs over the support $S := \mathop{\mathrm{supp}}\nolimits(P _ {X})$ so $\int _ {S} dF(x) = ℙ[X \in S] = 1$, and unlike $\delta _ {K}^{\ast}$, $\delta _ {K}$ can remain finite and decay as $K \to \infty$ on unbounded support $S = ℝ$ via weighted $L^{2}(P _ {X})$ bases (such as Hermite polynomials under Gaussian tails).

**Note.** Defines the projection approximation error function $r _ K(x) = m(x) - X _ K(x)^{\prime} \beta _ K$ in (20.12), the realized error $r _ K = r _ K(X)$, and the expected squared projection error $\delta _ K^2 = 𝔼[r _ K^2]$ in (20.13). Section 20.8 Stone-Weierstrass and Jackson Approximation Theory. Source passage: Ch_20/Ch_20.md, lines 329-339; manuscript p. 716.
