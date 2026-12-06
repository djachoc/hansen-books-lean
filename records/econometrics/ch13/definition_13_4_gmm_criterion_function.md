[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.4 GMM criterion function)

**Depends on:** Definition (13.2 moment equation model), Definition (13.3 method of moments estimator)

**Statement.**
More generally we know that when errors are non-homogeneous it can be more efficient to estimate by weighted least squares. Thus for some weight matrix $𝑾$ consider the estimator

$$
    \widehat{\beta}=\left(𝑮^{\prime} 𝑾 𝑮\right)^{-1}\left(𝑮^{\prime} 𝑾 \mu\right)=\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝒀\right) .
$$

This minimizes the weighted sum of squares $\eta^{\prime} 𝑾 \eta$. This solution is known as the **generalized method of moments (GMM)**.

The estimator is typically defined as follows. Given a set of moment equations (13.2) and an $\ell \times \ell$ weight matrix $𝑾\gt0$ the GMM criterion function is defined as

$$
    J(\beta)=n \bar{g} _ {n}(\beta)^{\prime} 𝑾 \bar{g} _ {n}(\beta) .
$$

The factor " $n$ " is not important for the definition of the estimator but is convenient for the distribution theory. The criterion $J(\beta)$ is the weighted sum of squared moment equation errors. When $𝑾=𝑰 _ {\ell}$ then $J(\beta)=n \bar{g} _ {n}(\beta)^{\prime} \bar{g} _ {n}(\beta)=n\left\Vert\bar{g} _ {n}(\beta)\right\Vert^{2}$, the square of the Euclidean length. Since we restrict attention to positive definite weight matrices $𝑾$ the criterion $J(\beta)$ is non-negative.

**Referenced equations:**

$$
    \bar{g} _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} g _ {i}(\beta) . \qquad (13.2)
$$

**Note (addendum).** Mathematical completion: Without loss of generality $𝑾 \in ℝ^{\ell \times \ell}$ is taken to be *symmetric* positive definite ($𝑾^{\prime} = 𝑾$, $𝑾 \gt 0$; any asymmetric matrix defines the identical quadratic form via its symmetric part $\frac{1}{2}(𝑾 + 𝑾^{\prime}){}$). Under $𝑾 \gt 0$, $(u, v) \mapsto u^{\prime}𝑾v$ is an inner product on $ℝ^{\ell}$ with norm $\Vert u\Vert _ {𝑾} := (u^{\prime}𝑾u)^{1/2} = \Vert 𝑾^{1/2}u\Vert$, so $J(\beta) = n\Vert\bar{g} _ {n}(\beta)\Vert _ {𝑾}^{2} \ge 0$ satisfies $J(\beta) = 0 \iff \bar{g} _ {n}(\beta) = 0$ (whereas for singular $𝑾 \ge 0$, $J(\beta) = 0 \iff \bar{g} _ {n}(\beta) \in \ker(𝑾){}$). In the motivating WLS formula $\widehat{\beta} = (𝑮^{\prime}𝑾𝑮)^{-1}(𝑮^{\prime}𝑾\mu)$ with $\mu = 𝒁^{\prime}𝒀$ and $𝑮 = 𝒁^{\prime}𝑿$, note that $\eta = \mu - 𝑮\beta = n\bar{g} _ {n}(\beta)$ gives $\eta^{\prime}𝑾\eta = nJ(\beta)$ and requires $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ so $𝑮^{\prime}𝑾𝑮 \gt 0$ is invertible (`Theorem A.4`).

**Note.** Section 13.4 Overidentified Moment Equations. Source passage: Ch_13/Ch_13.md, lines 105-119; manuscript p. 416.
