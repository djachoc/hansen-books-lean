[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.11 bootstrap sample mean)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
The bootstrap sample mean is

$$
    \bar{Y}^{\ast}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}^{\ast} .
$$

**Note (addendum).** Mathematical completion: In terms of the multinomial resampling counts $(N _ 1^\ast, \dots, N _ n^\ast) \sim \mathop{\mathrm{Multinomial}}\nolimits(n; n^{-1}, \dots, n^{-1})$ with $N _ j^\ast = \sum _ {i=1}^n \mathbb{1}\lbrace I _ i^\ast = j\rbrace$, the bootstrap sample mean admits the weighted-empirical-process representation $\bar{Y}^\ast = \frac{1}{n}\sum _ {j=1}^n N _ j^\ast Y _ j$ and $\sqrt{n}(\bar{Y}^\ast - \bar{Y}) = \frac{1}{\sqrt{n}}\sum _ {j=1}^n (N _ j^\ast - 1)(Y _ j - \bar{Y})$ (van der Vaart (1998, Chapter 23)), showing directly that $\bar{Y}^\ast$ lies in the convex hull $\mathop{\mathrm{conv}}\nolimits\lbrace Y _ 1, \dots, Y _ n\rbrace \subset ℝ^m$ for every bootstrap realization.

**Note.** Section 10.11 The Distribution of the Bootstrap Sample Mean. Source passage: Ch_10/Ch_10.md, lines 497-501; manuscript p. 270.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
