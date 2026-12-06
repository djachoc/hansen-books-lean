[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.4 multivariate Wold lag polynomial)

**Depends on:** Definition 15.1

**Statement.**
We can write the moving average representation using the lag operator notation as

$$
    Y _ {t}=\mu+\Theta(\mathrm{L}) e _ {t}
$$

where

$$
    \Theta(z)=\sum _ {\ell=0}^{\infty} \Theta _ {\ell} z^{\ell} .
$$

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell} \qquad (15.3)
$$

**Note (addendum).** Mathematical completion: Distinguish between the matrix-valued complex power series $\Theta(z) = \sum _ {\ell=0}^{\infty} \Theta _ {\ell}z^{\ell}$ ($z \in ℂ$) and the stochastic operator expression $\Theta(\mathrm{L})e _ t = \lim _ {N \to \infty} \sum _ {\ell=0}^N \Theta _ {\ell}e _ {t-\ell}$ defined in $L^2(\Omega, ℱ, ℙ; ℝ^m)$. Under `Theorem 15.2` with ${\Sigma \gt 0}$, Bessel's bound $\sum _ {\ell=0}^{\infty} \Vert\Theta _ {\ell}\Vert _ F^2 \lt \infty$ guarantees by Cauchy-Schwarz that $\Theta(z)$ converges absolutely and defines an analytic matrix function on the open unit disk $\lbrace z \in ℂ : \vert z\vert \lt 1\rbrace$, while $\sum _ {\ell=0}^N \Theta _ {\ell}e _ {t-\ell}$ converges in $L^2(\Omega; ℝ^m)$ because for $M \lt N$, $𝔼\Vert\sum _ {\ell=M+1}^N \Theta _ {\ell}e _ {t-\ell}\Vert^2 = \sum _ {\ell=M+1}^N \mathop{\mathrm{tr}}\nolimits(\Theta _ {\ell}\Sigma\Theta _ {\ell}^{\prime}) \to 0$; extending $\Theta(z)$ continuously to the unit circle $\vert z\vert = 1$ (as used in `Theorem 15.3` and `Definition (15.5 cumulative and long-run impulse response)`) requires stronger decay such as absolute summability $\sum _ {\ell=0}^{\infty} \Vert\Theta _ {\ell}\Vert \lt \infty$.

**Note.** Section 15.4 Multivariate Wold Decomposition. Source passage: Ch_15/Ch_15.md, lines 94-104; manuscript p. 514.
