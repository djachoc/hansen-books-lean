[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Result (9.8 Gaussian Hermite transform)

**Depends on:** Theorem 5.25, Definition (5.10 Hermite polynomials)

**Regime.** Standard normal density and the Hermite polynomials of nonnegative integer order.

**Delivers.** Integral identity relating the Gaussian MGF times a power of its argument to a Hermite-weighted integral.

**Statement.**
This implies that for any $j \geq 0$,

$$
    \exp \left(t^{2} / 2\right) t^{j}=\int _ {-\infty}^{\infty} e^{t x} H e _ {j}(x) \phi(x) d x .
$$

**Proof.**
By the formula for the normal MGF, the fact $H e _ {0}(x)=1$, and repeated integration by parts applying Theorem 5.25.4, we find

$$
    \begin{aligned}
    \exp \left(t^{2} / 2\right) & =\int _ {-\infty}^{\infty} e^{t x} \phi(x) d x \cr
    & =\int _ {-\infty}^{\infty} e^{t x} H e _ {0}(x) \phi(x) d x \cr
    & =t^{-1} \int _ {-\infty}^{\infty} e^{t x} H e _ {1}(x) \phi(x) d x \cr
    & =t^{-2} \int _ {-\infty}^{\infty} e^{t x} H e _ {2}(x) \phi(x) d x \cr
    & \vdots \cr
    & =t^{-j} \int _ {-\infty}^{\infty} e^{t x} H e _ {j}(x) \phi(x) d x .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Note that lines 276 and 303 write '5.25.4' for part 4 of Theorem 5.25, and dividing by $t^{-1}, \dots, t^{-j}$ in lines 281-284 requires $t \ne 0$ when $j \ge 1$ (using $0^{0} = 1$ at $j = 0$). A division-free proof valid for *every* complex $z \in ℂ$ (including $z = 0$ and pure-imaginary $z = i s$ needed for characteristic-function Edgeworth inversion in Bobkov, Chistyakov, and Götze (2023, Proposition 4.7.1) and Hall (1992, Section 2.2)) proceeds by induction on $j \ge 0$: for $j = 0$, completing the square gives $\int _ {-\infty}^{\infty} e^{zx}\phi(x)\thinspace dx = e^{z^{2}/2}$ (Theorem 5.1, Theorem 5.3, and analytic continuation); assuming the identity for $j$, part 4 of Theorem 5.25 gives $He _ {j+1}(x)\phi(x) = -\frac{d}{dx}(He _ {j}(x)\phi(x))$, and integration by parts (Theorem A.21) on $[-M, M]$ yields $\int _ {-M}^{M} e^{zx}He _ {j+1}(x)\phi(x)\thinspace dx = -[e^{zx}He _ {j}(x)\phi(x)] _ {-M}^{M} + z\int _ {-M}^{M} e^{zx}He _ {j}(x)\phi(x)\thinspace dx$. Because $\vert e^{zx}He _ {j}(x)\phi(x)\vert \le C _ {j,z}(1 + \vert x\vert^{j})e^{\vert z\vert\thinspace\vert x\vert - x^{2}/2}$ is integrable on $ℝ$ and vanishes as $\vert x\vert \to \infty$, letting $M \to \infty$ via Theorem A.26 eliminates the boundary terms and gives $\int _ {-\infty}^{\infty} e^{zx}He _ {j+1}(x)\phi(x)\thinspace dx = z(z^{j}e^{z^{2}/2}) = z^{j+1}e^{z^{2}/2}$ — and at $z = i s$ ($s \in ℝ$), $\int _ {-\infty}^{\infty} e^{isx}\thinspace d[-He _ {j}(x)\phi(x)] = (is)^{j+1}e^{-s^{2}/2}$.

**Note.** The chain of integrations by parts directly precedes the identity. The proof uses the standard normal MGF and the Hermite polynomials of Section 5.10. Section 9.8 Edgeworth Expansion for the Sample Mean. Source passage: Ch_09/Ch_09.md, lines 287-290; proof lines 276-286; manuscript p. 185.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9) (2) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/HermiteAndCornishFisher.lean#L75-L135). Also: [`result_9_8_gaussian_hermite_transform_integrable`](../../../lean/Hansen_PSE/Ch09/HermiteAndCornishFisher.lean#L137-L179), [`result_9_8_gaussian_hermite_transform_complex`](../../../lean/Hansen_PSE/Ch09/HermiteAndCornishFisher.lean#L181-L241)
