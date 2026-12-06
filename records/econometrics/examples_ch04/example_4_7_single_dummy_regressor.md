[Econometrics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.7 single dummy regressor)

**Depends on:** Assumption 4.1

**Statement.**
Indeed, it is not obvious if $\widehat{\beta}$ has a finite expectation or variance. Take the case of a single dummy variable regressor $D _ {i}$ with no intercept. Assume $ℙ\left[D _ {i}=1\right]=p\lt1$. Then

$$
    \widehat{\beta}=\frac{\sum _ {i=1}^{n} D _ {i} Y _ {i}}{\sum _ {i=1}^{n} D _ {i}}
$$

is well defined if $\sum _ {i=1}^{n} D _ {i}\gt0$. However, $ℙ\left[\sum _ {i=1}^{n} D _ {i}=0\right]=(1-p)^{n}\gt0$. This means that with positive (but small) probability $\widehat{\beta}$ does not exist. Consequently $\widehat{\beta}$ has no finite moments! We ignore this complication in practice but it does pose a conundrum for theory. This existence problem arises whenever there are discrete regressors.

**Note (addendum).** Mathematical completion: Requires $0 \lt p = ℙ[D _ {i} = 1] \lt 1$ (if $p = 1$, $ℙ[\sum _ {i=1}^{n}D _ {i} = 0] = 0$ and $\widehat{\beta} = \bar{Y}$; if $p = 0$, $\sum _ {i=1}^{n}D _ {i} = 0$ a.s.). Under `Assumption 4.1` with $0 \lt p \lt 1$, $\sum _ {i=1}^{n}D _ {i} \sim \mathrm{Binomial}(n, p)$ assigns positive mass $(1 - p)^{n} \gt 0$ to the rank-deficient event $\lbrace 𝑿'𝑿 = 0\rbrace$, where $\widehat{\beta} = 0/0$ is undefined in $ℝ$ so unconditional Lebesgue moments $𝔼\vert\widehat{\beta}\vert^{r}$ do not exist; however, restricting to the positive-probability full-rank event $ℰ _ {n} = \lbrace\sum _ {i=1}^{n}D _ {i} \gt 0\rbrace$ ($ℙ(ℰ _ {n}) = 1 - (1 - p)^{n} \gt 0$), if $𝔼[Y _ {i} \mid D _ {i} = 1] = \beta$ and $𝔼[Y _ {i}^{2} \mid D _ {i} = 1] = \beta^{2} + \sigma _ {1}^{2} \lt \infty$, then $𝔼[\widehat{\beta} \mid ℰ _ {n}] = \beta$ and $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid ℰ _ {n}] = \sigma _ {1}^{2}\thinspace 𝔼\bigl[(\sum _ {i=1}^{n}D _ {i})^{-1} \mid \sum _ {i=1}^{n}D _ {i} \gt 0\bigr] \lt \infty$ are completely well-defined and finite!

**Note.** Section 4.7 Unconditional Moments. Source passage: Ch_04/Ch_04.md, lines 299-305; manuscript p. 103.
