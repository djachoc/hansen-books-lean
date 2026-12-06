[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.5 overidentified linear IV moment model)

**Depends on:** Definition (13.2 moment equation model), Definition (13.2 identification of moment equations)

**Statement.**
In particular, we focus on the overidentified IV model with moment equations

$$
    g _ {i}(\beta)=Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right) \qquad (13.5)
$$

where $Z _ {i}$ is ${\ell \times 1}$ and $X _ {i}$ is $k \times 1$.

**Note (addendum).** Mathematical completion: Well-posedness of $𝔼[g _ {i}(\beta)] = 𝔼[Z _ {i}(Y _ {i} - X _ {i}^{\prime}\beta)]$ for all $\beta \in ℝ^{k}$ requires $𝔼\Vert Z _ {i}Y _ {i}\Vert \lt \infty$ and $𝔼[\Vert Z _ {i}\Vert\Vert X _ {i}\Vert] \lt \infty$ (implied via Cauchy–Schwarz by $𝔼[Y _ {i}^{2}], 𝔼\Vert X _ {i}\Vert^{2}, 𝔼\Vert Z _ {i}\Vert^{2} \lt \infty$ in `Assumption 12.1`), with $\ell \ge k \ge 1$ ("overidentified" strictly referring to $\ell \gt k$, while Section 13.6 also includes just-identified $\ell = k$). Under instrument validity $𝔼[Z _ {i}e _ {i}] = 0$ at $e _ {i} = Y _ {i} - X _ {i}^{\prime}\beta _ {0}$, linearity yields $𝔼[g _ {i}(\beta)] = 𝔼[Z _ {i}X _ {i}^{\prime}] (\beta _ {0} - \beta)$, so global moment identification ($𝔼[g _ {i}(\beta)] = 0 \iff \beta = \beta _ {0}$ on $ℝ^{k}$), local Jacobian identification, and positive-definite GMM criterion identification ($𝑾 \gt 0$) are all equivalent to the single rank condition $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {i}X _ {i}^{\prime}]) = k$ (`Definition 12.1`).

**Note.** Section 13.5 Linear Moment Models. Source passage: Ch_13/Ch_13.md, lines 137-143; manuscript p. 417.
