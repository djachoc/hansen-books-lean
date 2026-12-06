[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.14 linear projection onto infinite past history)

**Depends on:** Definition 14.1

**Statement.**
This idea extends to any Hilbert space including the infinite past history $\widetilde{Y} _ {t-1}=\left(\ldots, Y _ {t-2}, Y _ {t-1}\right)$. From the projection theorem for Hilbert spaces (see Theorem 2.3.1 of Brockwell and Davis (1991)) the projection $𝒫 _ {t-1}\left[Y _ {t}\right]=𝒫\left[Y _ {t} \mid \widetilde{Y} _ {t-1}\right]$ of $Y _ {t}$ onto $\widetilde{Y} _ {t-1}$ is unique and has a unique projection error

$$
    e _ {t}=Y _ {t}-𝒫 _ {t-1}\left[Y _ {t}\right] . \qquad (14.18)
$$

**Note (addendum).** Mathematical completion: Formalizing $𝒫 _ {t-1}[Y _ t]$ without circularly assuming an $\mathop{\mathrm{AR}}\nolimits(\infty)$ series requires finite second moments $𝔼[Y _ t^2] \lt \infty$ so each $Y _ t$ belongs to the real Hilbert space $L^2(\Omega, ℱ, ℙ)$ with inner product $\langle U, V \rangle = 𝔼[UV]$. Define the closed past linear subspace $ℳ _ {t-1} := \overline{\mathop{\mathrm{span}}\nolimits} _ {L^2}(\lbrace1\rbrace \cup \lbrace Y _ {t-\ell} : \ell \ge 1\rbrace) \subseteq L^2(\Omega, ℱ, ℙ)$. By the Hilbert-space Orthogonal Projection Theorem (Brockwell and Davis (1991, Theorem 2.3.1)), there exists a $ℙ$-a.s. unique element $𝒫 _ {t-1}[Y _ t] \in ℳ _ {t-1}$ minimizing $𝔼[(Y _ t - Z)^2]$ over all $Z \in ℳ _ {t-1}$, uniquely characterized by the orthogonality conditions $𝔼[(Y _ t - 𝒫 _ {t-1}[Y _ t])Z] = 0$ for every $Z \in ℳ _ {t-1}$ (equivalently $𝔼[e _ t] = 0$ and $𝔼[e _ t Y _ {t-\ell}] = 0$ for all ${\ell \ge 1}$, where $e _ t = Y _ t - 𝒫 _ {t-1}[Y _ t]$). When $Y _ t$ is non-Gaussian, $𝒫 _ {t-1}[Y _ t]$ need not equal the nonlinear conditional expectation $𝔼[Y _ t \mid ℱ _ {t-1}]$, which projects onto the larger closed subspace $L^2(\Omega, \sigma(Y _ {t-1}, Y _ {t-2}, \dots), ℙ) \supseteq ℳ _ {t-1}$ (`Theorem 2.7`).

**Note.** Section 14.14 Linear Projection. Source passage: Ch_14/Ch_14.md, lines 562-566; manuscript p. 460.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)
