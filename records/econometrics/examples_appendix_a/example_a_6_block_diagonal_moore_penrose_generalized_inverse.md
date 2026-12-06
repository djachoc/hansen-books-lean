[Econometrics: records](../README.md) / [`examples_appendix_a`](README.md)

### Example (A.6 block-diagonal Moore-Penrose generalized inverse)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.6 Moore-Penrose generalized inverse)

**Statement.**
For example, if

$$
    𝑨=\left[\begin{array}{cc}
    𝑨 _ {11} & 𝟎 \cr
    𝟎 & 𝟎
    \end{array}\right]
$$

and $𝑨 _ {11}^{-1}$ exists then

$$
    𝑨^{-}=\left[\begin{array}{cc}
    𝑨 _ {11}^{-1} & 𝟎 \cr
    𝟎 & 𝟎
    \end{array}\right] .
$$

**Note (addendum).** Mathematical completion: For rectangular $𝑨 = \bigl[\substack{𝑨 _ {11}\cr 𝟎 _ {(k-m) \times m}}\mkern4mu \substack{𝟎 _ {m \times (r-m)}\cr 𝟎 _ {(k-m) \times (r-m)}}\bigr] \in ℝ^{k \times r}$ with nonsingular $𝑨 _ {11} \in ℝ^{m \times m}$ ($1 \le m \le \min(k, r){}$), the off-diagonal zero blocks of $𝑨^{-} \in ℝ^{r \times k}$ have transposed dimensions $𝑨^{-} = \bigl[\substack{𝑨 _ {11}^{-1}\cr 𝟎 _ {(r-m) \times m}}\mkern4mu \substack{𝟎 _ {m \times (k-m)}\cr 𝟎 _ {(r-m) \times (k-m)}}\bigr]$. Verification of all four conditions in `Definition (A.6 Moore-Penrose generalized inverse)`: $𝑨𝑨^{-} = \mathop{\mathrm{diag}}\nolimits(𝑰 _ {m}, 𝟎 _ {(k-m)\times(k-m)})$ (symmetric), $𝑨^{-}𝑨 = \mathop{\mathrm{diag}}\nolimits(𝑰 _ {m}, 𝟎 _ {(r-m)\times(r-m)})$ (symmetric), $𝑨𝑨^{-}𝑨 = 𝑨$, and $𝑨^{-}𝑨𝑨^{-} = 𝑨^{-}$, so uniqueness of the Moore–Penrose inverse yields the formula.

**Note.** Section A.6 Rank and Inverse. Source passage: Appendix_A/Appendix_A.md, lines 349-365; manuscript p. 962.
