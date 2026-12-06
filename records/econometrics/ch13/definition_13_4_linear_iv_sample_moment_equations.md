[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.4 linear IV sample moment equations)

**Depends on:** Definition (13.2 moment equation model), Definition (13.3 method of moments estimator)

**Statement.**
In the instrumental variables model $g _ {i}(\beta)=Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)$. Thus (13.2) is

$$
    \bar{g} _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} g _ {i}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)=\frac{1}{n}\left(𝒁^{\prime} 𝒀-𝒁^{\prime} 𝑿 \beta\right) . \qquad (13.4)
$$

**Referenced equations:**

$$
    \bar{g} _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} g _ {i}(\beta) . \qquad (13.2)
$$

**Note (addendum).** Mathematical completion: With stacked data matrices $𝒁 = [Z _ {1}, \dots, Z _ {n}]^{\prime} \in ℝ^{n \times \ell}$, $𝑿 = [X _ {1}, \dots, X _ {n}]^{\prime} \in ℝ^{n \times k}$, and $𝒀 = (Y _ {1}, \dots, Y _ {n})^{\prime} \in ℝ^{n}$, we have $𝒁^{\prime}𝒀 = \sum _ {i=1}^{n}Z _ {i}Y _ {i} \in ℝ^{\ell}$ and $𝒁^{\prime}𝑿 = \sum _ {i=1}^{n}Z _ {i}X _ {i}^{\prime} \in ℝ^{\ell \times k}$, so $\beta \mapsto \bar{g} _ {n}(\beta)$ in (13.4) is an affine map $ℝ^{k} \to ℝ^{\ell}$. When $\ell \gt k$, $\dim\mathop{\mathrm{col}}\nolimits(𝒁^{\prime}𝑿) \le k \lt \ell$, so $\bar{g} _ {n}(\beta) = 0$ admits an exact solution if and only if $𝒁^{\prime}𝒀 \in \mathop{\mathrm{col}}\nolimits(𝒁^{\prime}𝑿)$, a proper linear subspace of $\ell$-dimensional Lebesgue measure zero.

**Note.** Section 13.4 Overidentified Moment Equations. Source passage: Ch_13/Ch_13.md, lines 93-97; manuscript p. 416.
