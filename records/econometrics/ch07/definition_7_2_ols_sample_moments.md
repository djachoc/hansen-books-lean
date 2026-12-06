[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.2 OLS sample moments)

**Depends on:** Definition (7.1 linear projection coefficient)

**Statement.**
First, observe that the OLS estimator

$$
    \widehat{\beta}=\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i}\right)=\widehat{𝑸} _ {X X}^{-1} \widehat{𝑸} _ {X Y}
$$

is a function of the sample moments $\widehat{𝑸} _ {X X}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}$ and $\widehat{𝑸} _ {X Y}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i}$.

**Note (addendum).** Mathematical completion: Even under `Assumption 7.1` ($𝑸 _ {XX} \gt 0$), at any fixed $n$ the sample second-moment matrix $\widehat{𝑸} _ {XX} = n^{-1}\sum _ {i=1}^{n} X _ {i}X _ {i}' \ge 0$ can be singular with positive probability: deterministically whenever $n \lt k$ ($\mathop{\mathrm{rank}}\nolimits(\widehat{𝑸} _ {XX}) \le n \lt k$), and with positive probability for every $n \ge k$ when $X$ has discrete support (for instance, if $X _ {i} = (1, D _ {i})'$ with $D _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Bernoulli}(p)$, $p \in (0, 1)$, then $ℙ(\det\widehat{𝑸} _ {XX} = 0) = p^{n} + (1 - p)^{n} \gt 0$). Adopting `Mathlib`'s total matrix-inverse convention (`Matrix.inv`, which maps singular matrices to ${0}$) or the Moore–Penrose pseudoinverse $\widehat{𝑸} _ {XX}^{+}$ outside $E _ {n} := \lbrace\det\widehat{𝑸} _ {XX} \gt 0\rbrace$ makes $\widehat{\beta} = \widehat{𝑸} _ {XX}^{-1}\widehat{𝑸} _ {XY}$ a globally defined Borel-measurable $ℝ^{k}$-valued random vector for all $n \ge 1$, while $ℙ(E _ {n}) \to 1$ under `Assumption 7.1` ensures the $\text{off-}E _ {n}$ convention contributes $o _ {p}(1)$.

**Note.** The XX and XY subscripts denote the regressor second moment and the regressor–outcome cross moment. Section 7.2 Consistency of Least Squares Estimator. Source passage: Ch_07/Ch_07.md, lines 26-32; manuscript p. 163.
