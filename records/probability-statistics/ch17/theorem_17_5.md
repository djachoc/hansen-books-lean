[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Theorem 17.5

**Depends on:** Definition (17.7 roughness of the second derivative), Definition (5.10 Hermite polynomials), Definition A.9, Theorem 1.11

**Regime.** Deterministic normal-density calculation for every integer m ≥ 0.

**Delivers.** Exact integrated squared mth derivative of the standard normal density in terms of its 2mth moment.

**Statement.**
**Theorem 17.5** For any integer $m \geq 0$,

$$
    R\left(\phi^{(m)}\right)=\frac{\mu _ {2 m}}{2^{m+1} \sqrt{\pi}} \qquad (17.18)
$$

where $\mu _ {2 m}=(2 m-1)!!=𝔼\left[\mathrm{Z}^{2 m}\right]$ is the $2 m^{t h}$ moment of the standard normal density.

**Proof.**
By $m$ applications of integration-by-parts, the fact $\phi^{(2 m)}(x)=H e _ {2 m}(x) \phi(x)$ where $H e _ {2 m}(x)$ is the $2 m^{t h}$ Hermite polynomial (see Section 5.10), the fact $\phi(x)^{2}=\phi(\sqrt{2} x) / \sqrt{2 \pi}$, the change-of-variables $u=x / \sqrt{2}$, an explicit expression for the Hermite polynomial, the normal moment $\int _ {-\infty}^{\infty} u^{2 m j} \phi(u) d u=(2 m-1)!!=(2 m)!/\left(2^{m} m!\right)$ (for the second equality see Section A.3), and the Binomial Theorem (Theorem 1.11), we find

$$
    \begin{aligned}
    R\left(\phi^{(m)}\right) & =\int _ {-\infty}^{\infty} \phi^{(m)}(x) \phi^{(m)}(x) d x \cr
    & =(-1)^{m} \int _ {-\infty}^{\infty} H e _ {2 m}(x) \phi(x)^{2} d x \cr
    & =\frac{(-1)^{m}}{\sqrt{2 \pi}} \int _ {-\infty}^{\infty} H e _ {2 m}(x) \phi(\sqrt{2} x) d x \cr
    & =\frac{(-1)^{m}}{2 \sqrt{\pi}} \int _ {-\infty}^{\infty} H e _ {2 m}(u / \sqrt{2}) \phi(u) d u \cr
    & =\frac{(-1)^{m}}{2 \sqrt{\pi}} \int _ {-\infty}^{\infty} \sum _ {j=0}^{m} \frac{(2 m)!}{j!(2 m-2 j)!2^{m}}(-1)^{j} u^{2 m-2 j} \phi(u) d u \cr
    & =\frac{(-1)^{m}(2 m)!}{2^{2 m+1} m!\sqrt{\pi}} \sum _ {j=0}^{m} \frac{m!}{j!(m-j)!}(-1)^{j} \cr
    & =\frac{(2 m)!}{2^{2 m+1} m!\sqrt{\pi}} \cr
    & =\frac{\mu _ {2 m}}{2^{m+1} \sqrt{\pi}}
    \end{aligned}
$$

as claimed.

**Note (printed slip).** The proof says u = x/√2, while the integral with Hermite argument u/√2 uses u = √2 x.

**Note (printed slip).** In the proof, the normal-moment integral prints the exponent ${2}m j$; its right-hand side $(2m-1)!!$ is the moment of order ${2}m$ (read $u^{2m}$).

**Note (addendum).** The penultimate binomial calculation sums alternating binomial coefficients, which sum to zero for m > 0. Integrating the preceding even powers supplies a factor 2ʲ inside the sum, and the printed positive next equality does not follow without it.

**Note (addendum).** Mathematical completion (audit of printed proof slips and complete proofs of (17.18)): Adopt the standard convention $(-1)!! := 1$ so $\mu _ 0 = 𝔼[Z^0] = 1$ at $m = 0$ (`Theorem 5.6` and `Result (A.3 double factorial identities)`). Note three printed slips in the proof of Theorem 17.5 in Section 17.16: (i) the prose writes $\text{"}u = x/\sqrt{2}$\", whereas the fourth line of the display correctly substitutes $u = \sqrt{2}x$ ($x = u/\sqrt{2}$, $dx = 2^{-1/2}\thinspace du$); (ii) the prose writes $\text{"}\int _ {-\infty}^\infty u^{2mj}\phi(u)\thinspace du$\" with an extraneous $j$ in the exponent instead of $\int _ {-\infty}^\infty u^{2m}\phi(u)\thinspace du = (2m - 1)!!$; and (iii) in the sixth line of the display, substituting $\int _ {-\infty}^\infty u^{2m-2j}\phi(u)\thinspace du = \frac{(2m - 2j)!}{2^{m-j}(m - j)!}$ into the fifth line leaves a factor $2^j$ inside the sum, giving $\sum _ {j=0}^m \frac{m!}{j!(m-j)!}(-2)^j = (1 - 2)^m = (-1)^m$ rather than the printed $\sum _ {j=0}^m \frac{m!}{j!(m-j)!}(-1)^j$ (which actually equals $(1 - 1)^m = 0$ for every $m \ge 1$!). *Corrected Hermite proof*: By `Definition (5.10 Hermite polynomials)`, $\phi^{(k)}(x) = (-1)^k He _ k(x)\phi(x)$ has super-exponential decay as $\vert x\vert \to \infty$, so all boundary terms $[\phi^{(m+k-1)}(x)\phi^{(m-k)}(x)] _ {-\infty}^\infty$ ($1 \le k \le m$) vanish in $m$-fold integration by parts (`Theorem A.21`), yielding $R(\phi^{(m)}) = (-1)^m \int _ {-\infty}^\infty \phi^{(2m)}(x)\phi(x)\thinspace dx = (-1)^m \int _ {-\infty}^\infty He _ {2m}(x)\phi(x)^2\thinspace dx$. Using $\phi(x)^2 = (2\pi)^{-1}e^{-x^2} = (2\pi)^{-1/2}\phi(\sqrt{2}x)$ and substituting $u = \sqrt{2}x$ ($dx = 2^{-1/2}\thinspace du$) gives $R(\phi^{(m)}) = \frac{(-1)^m}{2\sqrt{\pi}}\int _ {-\infty}^\infty He _ {2m}(u/\sqrt{2})\phi(u)\thinspace du$. Inserting $He _ {2m}(u/\sqrt{2}) = (2m)!\sum _ {j=0}^m \frac{(-1)^j}{j!(2m-2j)!2^j}\negthinspace\left(\frac{u}{\sqrt{2}}\right)^{2m-2j} = \frac{(2m)!}{2^m}\sum _ {j=0}^m \frac{(-1)^j}{j!(2m-2j)!} u^{2m-2j}$ from `Definition (5.10 Hermite polynomials)` and integrating term-by-term via `Theorem A.17` and `Theorem 5.6` ($\int _ {-\infty}^\infty u^{2m-2j}\phi(u)\thinspace du = \frac{(2m-2j)!}{2^{m-j}(m-j)!}$) yields $R(\phi^{(m)}) = \frac{(-1)^m(2m)!}{2^{2m+1}m!\sqrt{\pi}}\sum _ {j=0}^m \binom{m}{j}(-2)^j$. By `Theorem 1.11` (Binomial Theorem), $\sum _ {j=0}^m \binom{m}{j}1^{m-j}(-2)^j = (1 - 2)^m = (-1)^m$, so $(-1)^m(-1)^m = 1$ and $R(\phi^{(m)}) = \frac{(2m)!}{2^{2m+1}m!\sqrt{\pi}} = \frac{\mu _ {2m}}{2^{m+1}\sqrt{\pi}}$. *Alternative two-line Fourier–Plancherel proof*: By Bass (2024, Proposition 16.3) and Bass (2024, Proposition 16.5), $\widehat{\phi^{(m)}}(\xi) = (-i\xi)^m e^{-\xi^2/2}$, so Plancherel's theorem for $L^1 \cap L^2$ functions (Tsybakov (2009, Section 1.3)) and $u = \sqrt{2}\xi$ immediately give $R(\phi^{(m)}) = \frac{1}{2\pi}\int _ {-\infty}^\infty \xi^{2m}e^{-\xi^2}\thinspace d\xi = \frac{1}{2\sqrt{\pi}}\int _ {-\infty}^\infty (u/\sqrt{2})^{2m}\phi(u)\thinspace du = \frac{\mu _ {2m}}{2^{m+1}\sqrt{\pi}}$.

**Note.** Section 17.9 Reference Bandwidth. Source passage: Ch_17/Ch_17.md, lines 406-412; proof lines 665-680; manuscript p. 347.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/NormalReferenceAndRoughness.lean#L219-L347)
