[Econometrics: records](../README.md) / [`ch18`](README.md)

### Definition (18.3 two-way within-transformed regressor vector)

**Depends on:** Definition (18.2 difference-in-difference model with controls)

**Statement.**
Recall the two-way within transformation (17.65) and set $\ddot{Z} _ {i t}=\left(\ddot{D} _ {i t}, \ddot{X} _ {i t}^{\prime}\right)^{\prime}$.

**Referenced equations:**

$$
    \ddot{Y} _ {i t}=Y _ {i t}-\bar{Y} _ {i}-\widetilde{Y} _ {t}+\bar{Y} \qquad (17.65)
$$

**Note (addendum).** Mathematical completion: Formula (17.65) $\ddot{Z} _ {it} = Z _ {it} - \bar{Z} _ {i} - \widetilde{Z} _ {t} + \bar{Z}$ (with $\bar{Z} _ {i} = T^{-1}\sum _ {t=1}^{T} Z _ {it}$, $\widetilde{Z} _ {t} = N^{-1}\sum _ {i=1}^{N} Z _ {it}$, and $\bar{Z} = (NT)^{-1}\sum _ {i=1}^{N}\sum _ {t=1}^{T} Z _ {it}$) equals the orthogonal projection residual annihilating unit and time indicators *only in a balanced* $N \times T$ *panel*, where stacking $t = 1, \dots, T$ within $i = 1, \dots, N$ yields the symmetric idempotent Kronecker projector $𝑴 _ {\mathrm{TW}} = (𝑰 _ {N} - N^{-1}𝟏 _ {N}𝟏 _ {N}^{\prime}) \otimes (𝑰 _ {T} - T^{-1}𝟏 _ {T}𝟏 _ {T}^{\prime})$ of rank $(N - 1)(T - 1)$ for $N, T \ge 2$. Two consequences matter for formalization: first, $\ddot{Z} _ {it}$ couples unit $i$ to all other units $j \ne i$ through $\widetilde{Z} _ {t}$ and $\bar{Z}$ (so population moments $𝔼[\ddot{Z} _ {it}\ddot{Z} _ {it}^{\prime}]$ require a joint $N$-unit probability model); second, in an *unbalanced* panel, unit and time demeaning projectors do not commute, so (17.65) does not annihilate $u _ {i} + v _ {t}$ and $\ddot{Z} _ {it}$ must be defined as the exact OLS residual from projecting $Z _ {i t}$ onto the span of unit and time dummies (`Procedure (17.27 two-step residual regression for unbalanced two-way fixed effects)`).

**Note.** Section 18.3 Identification. Source passage: Ch_18/Ch_18.md, lines 100-100; manuscript p. 657.
