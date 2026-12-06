[Econometrics: records](../README.md) / [`exercises_ch23`](README.md)

### Exercise 23.9

**Depends on:** Definition (23.1 regression kink model), Example (23.1 Reinhart-Rogoff regression kink)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.9** The file `RR2010` contains the U.S. observations from the Reinhart and Rogoff (2010). The data set has observations on real GDP growth, debt/GDP, and inflation rates. Estimate the model (23.4) setting $Y$ as the inflation rate and $X$ as the debt ratio.

**Referenced equations:**

$$
    Y _ {t}=\beta _ {1}\left(X _ {t-1}-c\right) _ {-}+\beta _ {2}\left(X _ {t-1}-c\right) _ {+}+\beta _ {3} Y _ {t-1}+\beta _ {4}+e _ {t} \qquad (23.4)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posed NLLS estimation of (23.4) requires restricting the kink location $c$ to a compact trimmed interior interval strictly inside the observed range of $X _ {t-1}$ (so $(X _ {t-1} - c) _ {-}$ and $(X _ {t-1} - c) _ {+}$ are both non-zero and linearly independent), while point identification of $c$ and standard asymptotic inference require a non-zero slope change $\beta _ {1} \ne \beta _ {2}$ and stationarity $\vert\beta _ {3}\vert \lt 1$.

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 560-560; manuscript p. 788.

**Note (references).** (1) Reinhart, Carmen M. and Kenneth S. Rogoff (2010): “Growth in a time of debt,” *American Economic Review: Papers and Proceedings*, 100, 573-578. · [DOI 10.1257/aer.100.2.573](https://doi.org/10.1257/aer.100.2.573)
