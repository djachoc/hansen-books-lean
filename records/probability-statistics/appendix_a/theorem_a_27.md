[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.27

**Depends on:** Definition A.10, Definition A.17, Theorem A.23

**Regime.** deterministic; improper Gaussian integral over R

**Delivers.** closed-form identity int\_{-infinity}^{infinity} exp(-x^2) dx = sqrt(pi)

**Statement.**
**Theorem A.27** $\int _ {-\infty}^{\infty} \exp \left(-x^{2}\right) d x=\sqrt{\pi}$.

**Proof.**


$$
    \begin{aligned}
    \left(\int _ {0}^{\infty} \exp \left(-x^{2}\right) d x\right)^{2} & =\int _ {0}^{\infty} \exp \left(-x^{2}\right) d x \int _ {0}^{\infty} \exp \left(-y^{2}\right) d y \cr
    & =\int _ {0}^{\infty} \int _ {0}^{\infty} \exp \left(-\left(x^{2}+y^{2}\right)\right) d x d y \cr
    & =\int _ {0}^{\infty} \int _ {0}^{\pi / 2} r \exp \left(-r^{2}\right) d \theta d r \cr
    & =\frac{\pi}{2} \int _ {0}^{\infty} r \exp \left(-r^{2}\right) d r \cr
    & =\frac{\pi}{4} .
    \end{aligned}
$$

The third equality is the key. It makes the change-of-variables to polar coordinates $x=r \cos \theta$ and $y=r \sin \theta$ so that $x^{2}+y^{2}=r^{2}$. The Jacobian of this transformation is $r$. The region of integration in the $(x, y)$ units is the positive orthont (upper-right region), which corresponds to integrating $\theta$ from 0 to $\pi / 2$ in polar coordinates. The final two equalities are simple integration. Taking the square root we obtain

$$
    \int _ {0}^{\infty} \exp \left(-x^{2}\right) d x=\frac{\sqrt{\pi}}{2} .
$$

Since the integrals over the positive and negative real line are identical we obtain the stated result.

**Note (addendum).** Mathematical completion (valid proof of Theorem A.27): Completing the measure-theoretic and analytical justifications of the printed proof (`integral_gaussian` in `Mathlib`): (1) $I _ {+} := \int _ {0}^{\infty} e^{-x^{2}}\thinspace dx$ is finite and strictly positive since $e^{-1} \le \int _ {0}^{1} e^{-x^{2}}\thinspace dx \le I _ {+} \le \int _ {0}^{1} 1\thinspace dx + \int _ {1}^{\infty} e^{-x}\thinspace dx = 1 + e^{-1} \lt \infty$ (using $x^{2} \ge x$ for $x \ge 1$ and item 5 of `Theorem A.7`). (2) Combining the product $I _ {+}^{2} = (\int _ {0}^{\infty} e^{-x^{2}}\thinspace dx)(\int _ {0}^{\infty} e^{-y^{2}}\thinspace dy)$ into the double integral $\int _ {0}^{\infty}\int _ {0}^{\infty} e^{-(x^{2}+y^{2})}\thinspace dx\thinspace dy$ is justified by Tonelli's Theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)) because $(x, y) \mapsto e^{-x^{2}}e^{-y^{2}} = e^{-(x^{2}+y^{2})} \gt 0$ (item 4 of `Theorem A.7`) is continuous and nonnegative on $(0, \infty)^{2}$. (3) The polar coordinate step invokes the multivariate $C^{1}$-diffeomorphism change-of-variables theorem ($\int _ {V} h(𝒖)\thinspace d𝒖 = \int _ {U} h(\Phi(𝒗))\vert\det \mathrm{D}\Phi(𝒗)\vert\thinspace d𝒗$ for open $U, V \subseteq ℝ^{k}$, a $C^{1}$-diffeomorphism $\Phi : U \to V$, and measurable $h \ge 0$; Davidson (1994, Theorem 8.18) and Rudin (1976, Theorem 10.9)): here $\Phi(r, \theta) := (r\cos\theta, r\sin\theta)$ maps $U = (0, \infty) \times (0, \pi/2)$ bijectively onto the open positive orthant $V = (0, \infty)^{2}$ (with smooth inverse $(x, y) \mapsto (\sqrt{x^{2}+y^{2}}, \arctan(y/x)){}$) and has Jacobian determinant $\det\bigl[\substack{\cos\theta\cr \sin\theta}\mkern4mu \substack{-r\sin\theta\cr r\cos\theta}\bigr] = r(\cos^{2}\theta + \sin^{2}\theta) = r \gt 0$. (4) By Tonelli's Theorem and `Theorem A.20` with antiderivative $F(r) = -\frac{1}{2}e^{-r^{2}}$, $\int _ {0}^{\infty} r e^{-r^{2}}\thinspace dr = \lim _ {R \to \infty} (\frac{1}{2} - \frac{1}{2}e^{-R^{2}}) = \frac{1}{2}$, giving $I _ {+}^{2} = \frac{\pi}{2}\cdot\frac{1}{2} = \frac{\pi}{4}$, $I _ {+} = \frac{\sqrt{\pi}}{2} \gt 0$, and $\int _ {-\infty}^{\infty} e^{-x^{2}}\thinspace dx = 2I _ {+} = \sqrt{\pi}$ via $x \mapsto -x$ on $(-\infty, 0)$ (Davidson (1994, Theorem 8.12)); rescaling $x = (z - \mu)/(\sqrt{2}\sigma)$ for ${\sigma \gt 0}$ immediately normalizes the $\mathrm{N}(\mu, \sigma^{2})$ density $\int _ {-\infty}^{\infty} \frac{1}{\sqrt{2\pi}\sigma}\exp(-(z - \mu)^{2}/(2\sigma^{2}))\thinspace dz = 1$ in `Theorem 5.1`.

**Note.** Section A.9 Gaussian Integral. Source passage: Appendix_A/Appendix_A.md, lines 306-306; proof lines 308-326; manuscript p. 378.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L375-L379)
