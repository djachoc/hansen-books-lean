[Econometrics: records](../README.md) / [`exercises_ch19`](README.md)

### Exercise 19.2

**Depends on:** Definition (19.8 AMSE and AIMSE)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 19.2** Show that (19.6) minimizes the AIMSE (19.5).

**Referenced equations:**

$$
    \mathop{\mathrm{AIMSE}}\nolimits \stackrel{\text { def }}{=} \int _ {S} \mathop{\mathrm{AMSE}}\nolimits(x) f(x) w(x) d x=\int _ {S}\left(h^{4} B(x)^{2}+\frac{R _ {K} \sigma^{2}(x)}{n h f(x)}\right) f(x) w(x) d x=h^{4} \bar{B}+\frac{R _ {K}}{n h} \bar{\sigma}^{2} \qquad (19.5)
$$

$$
    h _ {0}=\left(\frac{R _ {K} \bar{\sigma}^{2}}{4 \bar{B}}\right)^{1 / 5} n^{-1 / 5} . \qquad (19.6)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Minimizing (19.5) over the bandwidth domain $h \in (0, \infty)$ requires assuming $n \ge 1$, $0 \lt R _ {K} \lt \infty$, $0 \lt \bar{\sigma}^{2} \lt \infty$, and $0 \lt \bar{B} \lt \infty$ so that (19.6) is finite and strictly positive and defines a unique interior global minimum on $(0, \infty)$.

**Note.** Asks for a proof of Theorem 19.3. Section 19.27 Exercises. Source passage: Ch_19/Ch_19.md, lines 1211-1211; manuscript p. 704.
