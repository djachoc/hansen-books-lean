[Econometrics: records](../README.md) / [`examples_ch03`](README.md)

### Example (3.19 leverage in wage regressions)

**Depends on:** Example (Section 3.7 Illustration), Definition (3.19 maximum leverage)

**Statement.**
The maximal leverage value (3.41) will change depending on the choice of regressors. For example, consider equation (3.13), the wage regression for single Asian men which has $n=268$ observations. This regression has $\bar{h}=0.33$. If the squared experience regressor is omitted the leverage drops to $\bar{h}=0.10$. If a cubic in experience is added it increases to $\bar{h}=0.76$. And if a fourth and fifth power are added it increases to $\bar{h}=0.99$.

**Referenced equations:**

$$
    \bar{h}=\max _ {1 \leq i \leq n} h _ {i i} . \qquad (3.41)
$$

$$
    \widehat{\log (\textit{wage})}=0.143 \textit{education}+0.036 \textit{experience}-0.071 \textit{experience}^{2} / 100+0.575 \text {. } \qquad (3.13)
$$

**Note (addendum).** Mathematical completion: The monotonic increase of $\bar{h}$ (${0.10 \to 0.33 \to 0.76 \to 0.99}$) as polynomial powers are added is an instance of **pointwise leverage monotonicity** in nested full-rank designs: for $𝑿 = [𝑿 _ {1}\mkern5mu 𝑿 _ {2}]$ with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k _ {1} + k _ {2}$ and $\widetilde{𝑿} _ {2} := 𝑴 _ {1}𝑿 _ {2}$, orthogonality $𝑿 _ {1}^{\prime}\widetilde{𝑿} _ {2} = 𝟎$ yields $𝑷 _ {[𝑿 _ {1},𝑿 _ {2}]} = 𝑷 _ {1} + \widetilde{𝑿} _ {2}(\widetilde{𝑿} _ {2}^{\prime}\widetilde{𝑿} _ {2})^{-1}\widetilde{𝑿} _ {2}^{\prime}$ (Magnus and Neudecker (2019, Theorem 2.8)), whose $(i, i)$ entry satisfies $h _ {ii}([𝑿 _ {1}\mkern5mu 𝑿 _ {2}]) = h _ {ii}(𝑿 _ {1}) + \widetilde{X} _ {2i}^{\prime}(\widetilde{𝑿} _ {2}^{\prime}\widetilde{𝑿} _ {2})^{-1}\widetilde{X} _ {2i} \ge h _ {ii}(𝑿 _ {1})$ for **every** $i = 1, \dots, n$, and hence $\bar{h}([𝑿 _ {1}\mkern5mu 𝑿 _ {2}]) \ge \bar{h}(𝑿 _ {1})$.

**Note.** Section 3.19 Leverage Values. Source passage: Ch_03/Ch_03.md, lines 1059-1059; manuscript p. 82.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
