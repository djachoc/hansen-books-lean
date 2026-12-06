[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example 14.2

**Depends on:** Definition 14.2

**Statement.**
**Example 14.2** $Y _ {t}=Z$ for some random variable $Z$.

**Note (addendum).** Mathematical completion: For any real-valued random variable $Z$ on $(\Omega, ℱ, ℙ)$ (without any moment requirement), setting $Y _ t = Z$ for all $t \in ℤ$ gives $(Y _ t, \dots, Y _ {t+\ell}) = (Z, \dots, Z) = (Y _ 0, \dots, Y _ \ell)$ identically on $\Omega$ for all $t \in ℤ$ and $\ell \in ℕ _ 0$, so $(Y _ t) _ {t \in ℤ}$ is strictly stationary (`Definition 14.2`). However, whenever $Z$ is non-degenerate ($\exists c \in ℝ$ with $0 \lt ℙ(Z \le c) \lt 1$), the shift-invariant event $\lbrace\forall t \in ℤ,\thinspace Y _ t \le c\rbrace = \lbrace Z \le c\rbrace$ has probability strictly between ${0}$ and ${1}$, so $(Y _ t) _ {t \in ℤ}$ is NOT ergodic (`Definition (14.7 time-shift invariant and trivial events)`), and the sample mean $\bar{Y} _ n = Z$ fails to converge in probability to $𝔼[Z]$.

**Note.** Illustrates a strictly stationary scalar process (constant across time). Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 137-137; manuscript p. 449.
