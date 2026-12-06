[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition (2.26 finite absolute moment)

**Depends on:** Definition 2.23

**Statement.**
More generally, $X$ has a finite $r^{t h}$ moment if

$$
    𝔼\vert X\vert^{r}\lt\infty . \qquad (2.10)
$$

**Note (addendum).** Mathematical completion: Implicitly $r \gt 0$ (for $r = 0$ with $0^{0} := 1$, $𝔼\vert X\vert^{0} = 1 \lt \infty$ holds trivially for every random variable, while negative orders $r \lt 0$ additionally require $ℙ[X = 0] = 0$); in Mathlib, $r \gt 0$ and $𝔼\vert X\vert^{r} \lt \infty$ corresponds to `MeasureTheory.MemLp X (ENNReal.ofReal r) P`.

**Note.** Section 2.26 Expectation: Mathematical Details. Source passage: Ch_02/Ch_02.md, lines 1398-1402; manuscript p. 52.
