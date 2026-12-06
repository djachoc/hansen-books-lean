[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.17

**Depends on:** Definition 2.21, Definition 2.18, Definition 2.12

**Regime.** MGF finite in a neighborhood of zero. The proof treats a continuously distributed random variable.

**Delivers.** The value at zero is one and the derivatives there give the raw moments.

**Statement.**
**Theorem 2.17 Moments and the MGF**. If $M(t)$ is finite for $t$ in a neighborhood of 0 then $M(0)=1$,

$$
    \begin{aligned}
    & \left.\frac{d}{d t} M(t)\right\vert _ {t=0}=𝔼[X], \cr
    & \left.\frac{d^{2}}{d t^{2}} M(t)\right\vert _ {t=0}=𝔼\left[X^{2}\right],
    \end{aligned}
$$

and

$$
    \left.\frac{d^{m}}{d t^{m}} M(t)\right\vert _ {t=0}=𝔼\left[X^{m}\right],
$$

for any moment which is finite.

**Proof.**
We use the assumption that $X$ is continuously distributed. Then

$$
    M(t)=\int _ {-\infty}^{\infty} \exp (t x) f(x) d x
$$

so

$$
    M(0)=\int _ {-\infty}^{\infty} \exp (0 x) f(x) d x=\int _ {-\infty}^{\infty} f(x) d x=1.
$$

The first derivative is

$$
    \begin{aligned}
    \frac{d}{d t} M(t) & =\frac{d}{d t} \int _ {-\infty}^{\infty} \exp (t x) f(x) d x \cr
    & =\int _ {-\infty}^{\infty} \frac{d}{d t} \exp (t x) f(x) d x \cr
    & =\int _ {-\infty}^{\infty} \exp (t x) x f(x) d x.
    \end{aligned}
$$

Evaluated at $t=0$ we find

$$
    \left.\frac{d}{d t} M(t)\right\vert _ {t=0}=\int _ {-\infty}^{\infty} \exp (0 x) x f(x) d x=\int _ {-\infty}^{\infty} x f(x) d x=𝔼[X]
$$

as claimed. Similarly

$$
    \begin{aligned}
    \frac{d^{m}}{d t^{m}} M(t) & =\int _ {-\infty}^{\infty} \frac{d^{m}}{d t^{m}} \exp (t x) f(x) d x \cr
    & =\int _ {-\infty}^{\infty} \exp (t x) x^{m} f(x) d x
    \end{aligned}
$$

so

$$
    \left.\frac{d^{m}}{d t^{m}} M(t)\right\vert _ {t=0}=\int _ {-\infty}^{\infty} \exp (0 x) x^{m} f(x) d x=\int _ {-\infty}^{\infty} x^{m} f(x) d x=𝔼\left[X^{m}\right]
$$

as claimed.

**Note (addendum).** Mathematical completion (automatic finiteness of all moments, dominated-convergence proof, and power-series analyticity): (1) *Automatic finiteness of all moments*: Explicitly interpret 'in a neighborhood of ${0}$' as an *open* interval $(-t _ {0}, t _ {0})$ with $t _ {0} \gt 0$ on which $M(t) \lt \infty$. Then the trailing proviso 'for any moment which is finite' is automatically satisfied for *every* integer $m \ge 1$: fixing $t _ {1} \in (0, t _ {0})$, the Maclaurin term $e^{t _ {1}\vert x\vert} \ge \frac{t _ {1}^{m}\vert x\vert^{m}}{m!}$ (Definition A.10) yields $\vert x\vert^{m} \le m!\thinspace t _ {1}^{-m}e^{t _ {1}\vert x\vert} \le m!\thinspace t _ {1}^{-m}(e^{t _ {1}x} + e^{-t _ {1}x})$ for all $x \in ℝ$, whence $𝔼\vert X\vert^{m} \le m!\thinspace t _ {1}^{-m}(M(t _ {1}) + M(-t _ {1})) \lt \infty$. (2) *Rigorous proof for arbitrary distributions without assuming a density*: The printed proof assumes $X$ has a density and exchanges $\frac{d^{m}}{dt^{m}}$ with $\int _ {-\infty}^{\infty}$ without justification. For any random variable $X$ with $M(t) \lt \infty$ on $(-t _ {0}, t _ {0})$ (compare Theorem A.22 and Davidson (1994, Theorem 9.31)), first $M(0) = 𝔼[e^{0}] = 1$. Fix any $r \in (0, t _ {0})$ and set $\delta := (t _ {0} - r)/2 \gt 0$, so $r + \delta = (t _ {0} + r)/2 \lt t _ {0}$. For every $m \ge 0$, $s \in [-r, r]$, and $x \in ℝ$, $\vert x\vert^{m+1}e^{sx} \le \vert x\vert^{m+1}e^{r\vert x\vert} \le (m + 1)!\thinspace\delta^{-(m+1)}e^{(r+\delta)\vert x\vert} \le (m + 1)!\thinspace\delta^{-(m+1)}(e^{(r+\delta)x} + e^{-(r+\delta)x}) =: G _ {m+1}(x)$, with $𝔼[G _ {m+1}(X)] = (m + 1)!\thinspace\delta^{-(m+1)}(M(r + \delta) + M(-(r + \delta))) \lt \infty$. By induction on $m \ge 0$, suppose $M^{(m)}(t) = 𝔼[X^{m}e^{t X}]$ on $(-r, r)$. For fixed $t \in (-r, r)$ and $0 \lt \vert h\vert \lt r - \vert t\vert$, the mean value theorem (Theorem A.14) applied to $s \mapsto X^{m}e^{sX}$ gives $\left\vert\frac{X^{m}e^{(t+h)X} - X^{m}e^{tX}}{h}\right\vert = \vert X^{m+1}e^{\xi X}\vert \le G _ {m+1}(X) \in L^{1}(ℙ)$ for some $\xi$ between $t$ and $t + h$ ($\vert\xi\vert \lt r$); since the difference quotient converges pointwise to $X^{m+1}e^{t X}$ as $h \to 0$, Lebesgue's dominated convergence theorem (Theorem A.26; Bass (2024, Theorem 7.9); `hasDerivAt_integral_of_dominated_loc_of_deriv_le` in Mathlib) gives $M^{(m+1)}(t) = 𝔼[X^{m+1}e^{t X}]$ on $(-r, r)$, and evaluating at $t = 0$ yields $M^{(m)}(0) = 𝔼[X^{m}]$ for all $m \ge 1$. Moreover, for every $\vert t\vert \lt t _ {0}$, $\sum _ {m=0}^{\infty}𝔼\left[\frac{\vert tX\vert^{m}}{m!}\right] = 𝔼[e^{\vert tX\vert}] \le M(t) + M(-t) \lt \infty$ by Tonelli's theorem, so Fubini's theorem (Theorem A.23) gives the convergent power series $M(t) = \sum _ {m=0}^{\infty}𝔼[X^{m}]\frac{t^{m}}{m!}$ on $(-t _ {0}, t _ {0})$.

**Note.** Section 2.23 Moment Generating Function. Source passage: Ch_02/Ch_02.md, lines 1174-1189; proof lines 1217-1260; manuscript p. 49.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MGFAndCumulants.lean#L78-L84)
