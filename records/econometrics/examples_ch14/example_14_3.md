[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example 14.3

**Depends on:** Definition 14.2

**Statement.**
**Example 14.3** $Y _ {t}=(-1)^{t} Z$ for a random variable $Z$ which is symmetrically distributed about 0 .

**Note (addendum).** Mathematical completion: Symmetry of $Z$ about ${0}$ means $Z \stackrel{d}{=} -Z$. Fix $t \in ℤ$ and $\ell \in ℕ _ 0$: if $t$ is even, $(Y _ t, Y _ {t+1}, \dots, Y _ {t+\ell}) = (Z, -Z, \dots, (-1)^\ell Z) = (Y _ 0, Y _ 1, \dots, Y _ \ell)$; if $t$ is odd, $(Y _ t, Y _ {t+1}, \dots, Y _ {t+\ell}) = (-Z, Z, \dots, (-1)^{\ell+1}Z) = L(-Z)$ where $L : ℝ \to ℝ^{\ell+1}$ is the continuous linear map $z \mapsto (z, -z, \dots, (-1)^\ell z)$, so $-Z \stackrel{d}{=} Z$ implies $L(-Z) \stackrel{d}{=} L(Z) = (Y _ 0, \dots, Y _ \ell)$, proving strict stationarity (`Definition 14.2`). Conversely, if $Z$ is NOT symmetric about ${0}$ ($Z \stackrel{d}{\ne} -Z$), then $Y _ 1 = -Z \stackrel{d}{\ne} Z = Y _ 0$, so strict stationarity fails.

**Note.** Illustrates a strictly stationary scalar process. Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 139-139; manuscript p. 449.
