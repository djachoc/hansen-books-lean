[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Result (9.8 Edgeworth expansion of the sample mean)

**Depends on:** Definition (9.8 Edgeworth expansion), Definition (9.8 even and odd functions), Result (9.8 Gaussian Hermite transform), Theorem 8.3, Theorem 5.25, Definition (2.24 cumulant generating function), Definition (2.24 cumulants), Definition (5.10 Hermite polynomials)

**Regime.** Random sample, finite fourth moment and the characteristic-function condition stated on folio 184. The derivation sets the mean to zero and the variance to one.

**Delivers.** Second-order distribution expansion for the standardized sample mean, with Hermite-polynomial corrections for skewness and kurtosis.

**Statement.**
Let $G _ {n}(x)$ be the distribution function of the normalized mean $Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right) / \sigma$ for a random sample.

It equals

$$
    G _ {n}(x)=\Phi(x)-n^{-1 / 2} \frac{\kappa _ {3}}{6} H e _ {2}(x) \phi(x)-n^{-1}\left(\frac{\kappa _ {4}}{24} H e _ {3}(x)+\frac{\kappa _ {3}^{2}}{72} H e _ {5}(x)\right) \phi(x)+o\left(n^{-1}\right) \qquad (9.11)
$$

where $\Phi(x)$ and $\phi(x)$ are the standard normal distribution and density functions, $\kappa _ {3}$ and $\kappa _ {4}$ are the third and fourth cumulants of $X$, and $H e _ {j}(x)$ is the $j^{t h}$ Hermite polynomial (see Section 5.10).

Sufficient regularity conditions for the validity of the Edgeworth expansion (9.11) are $𝔼\left[X^{4}\right]\lt\infty$ and that the characteristic function of $X$ is bounded below one. This latter – known as Cramer's condition – requires $X$ to have an absolutely continuous distribution.

The expression (9.11) shows that the exact distribution $G _ {n}(x)$ can be written as the sum of the normal distribution, a $n^{-1 / 2}$ correction for the main effect of skewness, and a $n^{-1}$ correction for the main effect of kurtosis and the seconary effect of skewness. The $n^{-1 / 2}$ skewness correction is an even function ${ }^{2}$ of $x$ which means that it changes the distribution function symmetrically about zero. This means that this term captures skewness in the distribution of $Z _ {n}$. The $n^{-1}$ correction is an odd function ${ }^{3}$ of $x$ which means that this term moves probability mass symmetrically either away from, or towards, the center. This term captures kurtosis in the distribution of $Z _ {n}$.

**Proof.**
We now derive (9.11) using the moment generating function $M _ {n}(t)=𝔼\left[\exp \left(t Z _ {n}\right)\right]$ of the normalized mean $Z _ {n}$. For a more rigorous argument the characteristic funtion could be used with minimal change in details. For simplicity assume $\mu=0$ and $\sigma^{2}=1$. In the proof of the central limit theorem (Theorem 8.3) we showed that

$$
    M _ {n}(t)=\exp \left(n K\left(\frac{t}{\sqrt{n}}\right)\right)
$$

where $K(t)=\log (𝔼[\exp (t X)])$ is the cumulant generating function of $X$ (see Section 2.24). By a series expansion about $t=0$, the facts $K(0)=K^{(1)}(0)=0, K^{(2)}(0)=1, K^{(3)}(0)=\kappa _ {3}$ and $K^{(4)}(0)=\kappa _ {4}$, this equals

$$
    \begin{aligned}
    M _ {n}(t) & =\exp \left(\frac{t^{2}}{2}+n^{-1 / 2} \frac{\kappa _ {3}}{6} t^{3}+n^{-1} \frac{\kappa _ {4}}{24} t^{4}+o\left(n^{-1}\right)\right) \cr
    & =\exp \left(t^{2} / 2\right)+n^{-1 / 2} \exp \left(t^{2} / 2\right) \frac{\kappa _ {3}}{6} t^{3}+n^{-1} \exp \left(t^{2} / 2\right)\left(\frac{\kappa _ {4}}{24} t^{4}+\frac{\kappa _ {3}^{2}}{72} t^{6}\right)+o\left(n^{-1}\right) . \qquad (9.12)
    \end{aligned}
$$

The second line holds by a second-order expansion of the exponential function.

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

This implies that for any $j \geq 0$,

$$
    \exp \left(t^{2} / 2\right) t^{j}=\int _ {-\infty}^{\infty} e^{t x} H e _ {j}(x) \phi(x) d x .
$$

Substituting into (9.12) we find

$$
    \begin{aligned}
    M _ {n}(t) & =\int _ {-\infty}^{\infty} e^{t x} \phi(x) d x+n^{-1 / 2} \frac{\kappa _ {3}}{6} \int _ {-\infty}^{\infty} e^{t x} H e _ {3}(x) \phi(x) d x \cr
    & +n^{-1}\left(\frac{\kappa _ {4}}{24} \int _ {-\infty}^{\infty} e^{t x} H e _ {4}(x) \phi(x) d x+\frac{\kappa _ {3}^{2}}{72} \int _ {-\infty}^{\infty} e^{t x} H e _ {6}(x) \phi(x) d x\right)+o\left(n^{-1}\right) \cr
    & =\int _ {-\infty}^{\infty} e^{t x}\left(\phi(x)+n^{-1 / 2} \frac{\kappa _ {3}}{6} H e _ {3}(x) \phi(x)+n^{-1}\left(\frac{\kappa _ {4}}{24} H e _ {4}(x) \phi(x)+\frac{\kappa _ {3}^{2}}{72} H e _ {6}(x) \phi(x)\right)\right) d x \cr
    & =\int _ {-\infty}^{\infty} e^{t x} d\left(\Phi(x)-n^{-1 / 2} \frac{\kappa _ {3}}{6} H e _ {2}(x) \phi(x)-n^{-1}\left(\frac{\kappa _ {4}}{24} H e _ {3}(x)+\frac{\kappa _ {3}^{2}}{72} H e _ {5}(x)\right) \phi(x)\right)
    \end{aligned}
$$

where the third equality uses Theorem 5.25.4. The final line shows that this is the MGF of the distribution in brackets which is (9.11). We have shown that the MGF expansion of $Z _ {n}$ equals that of (9.11), so they are identical as claimed.

**Note (printed slip).** In the final display of the derivation, the $+ o(n^{-1})$ remainder is omitted from the last two lines; both equalities hold up to $+ o(n^{-1})$.

**Note (addendum).** Equation (9.11) describes $\kappa _ 3$ and $\kappa _ 4$ as the third and fourth cumulants of $X$, whereas for general ${\sigma \neq 1}$ the standardized mean $Z _ n = \sqrt{n}(\bar{X} _ n - \mu)/\sigma$ requires the standardized cumulants $\kappa _ 3/\sigma^3$ and $\kappa _ 4/\sigma^4$ (the cumulants of $(X-\mu)/\sigma$), which coincide with $\kappa _ 3$ and $\kappa _ 4$ only under the normalization $\sigma^2 = 1$ used in the derivation.

**Note (addendum).** Cramér's condition is $\limsup _ {\vert t\vert\to\infty}\vert 𝔼[e^{itX}]\vert \lt 1$ (at $t=0$ every characteristic function equals ${1}$), and absolute continuity is sufficient for Cramér's condition rather than necessary: for instance, a ${1}/2\text{–}{1}/2$ mixture of a point mass at ${0}$ and $\mathrm{N}(0,1)$ satisfies $\limsup _ {\vert t\vert\to\infty}\vert 𝔼[e^{itX}]\vert = 1/2 \lt 1$ without being absolutely continuous.

**Note (addendum).** Mathematical completion (standardized cumulants, Cramér's condition with lattice Bernoulli counterexample, and Esseen smoothing proof): Three essential specifications complete (9.11): (1) *Standardized cumulants for general* ${\sigma \ne 1}$: Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. with $\mu = 𝔼[X _ {1}]$, $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[X _ {1}] \gt 0$, and $𝔼[X _ {1}^{4}] \lt \infty$. Line 253 calls $\kappa _ {3}, \kappa _ {4}$ the cumulants of $X$ (matching line 261 where $\sigma^{2} = 1$), whereas for general ${\sigma \gt 0}$, $Z _ {n} = \sqrt{n}(\bar{X} _ {n} - \mu)/\sigma$ requires the *standardized* cumulants $\kappa _ {3} = 𝔼[(X _ {1} - \mu)^{3}]/\sigma^{3}$ (skewness) and $\kappa _ {4} = 𝔼[(X _ {1} - \mu)^{4}]/\sigma^{4} - 3$ (excess kurtosis) of $Y _ {i} := (X _ {i} - \mu)/\sigma$ (`Definition (2.24 cumulants)` and `Result (6.17 cumulants of the normalized sample mean)`), with $H e _ {2}(x) = x^{2} - 1$, $H e _ {3}(x) = x^{3} - 3x$, and $H e _ {5}(x) = x^{5} - 10x^{3} + 15x$ (`Definition (5.10 Hermite polynomials)`). (2) *Exact Cramér condition and lattice Bernoulli counterexample*: Because $\varphi _ {X}(0) = 1$ always, line 257's 'characteristic function of $X$ is bounded below one' means *Cramér's condition* $\limsup _ {\vert t\vert \to \infty} \vert 𝔼[e^{itX _ {1}}]\vert \lt 1$ (Hall (1992, Section 2.2)), which does *not* require $X _ {1}$ to be purely absolutely continuous — by the Riemann-Lebesgue lemma (Hall (1992, Section 2.4)), it holds whenever the law of $X _ {1}$ is nonsingular (has any nonzero absolutely continuous component, e.g., $\frac{1}{2}\delta _ {0} + \frac{1}{2}\mathrm{N}(0, 1){}$). Why does the printed MGF argument fail without Cramér's condition? First, $𝔼[X _ {1}^{4}] \lt \infty$ does not ensure $M _ {X}(t) \lt \infty$ for $t \ne 0$, so one must use $\varphi _ {Z _ {n}}(t) = [\varphi _ {Y _ {1}}(t/\sqrt{n})]^{n}$; second, even when $M _ {X}(t)$ is entire, $\text{pointwise-in-}t$ MGF/CF agreement up to $o(n^{-1})$ does *not* imply CDF agreement up to $o(n^{-1})$! Take i.i.d. symmetric Bernoulli / Rademacher $X _ {i} \in \lbrace-1, 1\rbrace$ with $ℙ[X _ {i} = \pm 1] = 1/2$ ($\mu = 0$, $\sigma = 1$, $\kappa _ {3} = 0$, $\kappa _ {4} = -2$, $M _ {X}(t) = \cosh t$ entire satisfying (9.12) for every $t \in ℝ$, but $\vert\varphi _ {X}(\pi k)\vert = \vert\cos(\pi k)\vert = 1$): for even $n = 2m$, Stirling's formula gives a jump at $x = 0$ of size $G _ {2m}(0) - G _ {2m}(0-) = ℙ[Z _ {2m} = 0] = \binom{2m}{m}2^{-2m} = \sqrt{\frac{2}{\pi n}}(1 + O(n^{-1}))$, so for *every* continuous function $H : ℝ \to ℝ$ (in particular the right-hand side $P _ {2}$ of (9.11)), $2\sup _ {x \in ℝ} \vert G _ {2m}(x) - H(x)\vert \ge \vert G _ {2m}(0) - H(0)\vert + \lim _ {\eta \downarrow 0} \vert G _ {2m}(-\eta) - H(-\eta)\vert \ge G _ {2m}(0) - G _ {2m}(0-) = \sqrt{\frac{2}{\pi n}}(1 + O(n^{-1}))$, forcing $\sup _ {x \in ℝ} \vert G _ {2m}(x) - P _ {2}(x)\vert \ge (2\pi n)^{-1/2} - O(n^{-3/2})$, an $\Omega(n^{-1/2})$ barrier that prevents even $o(n^{-1/2})$ approximation unless the oscillatory lattice sawtooth term $n^{-1/2}bR((n^{1/2}x - na)/b)\phi(x)$ ($R(u) = \lfloor u\rfloor - u + \frac{1}{2}$) of Hall (1992, Section 2.2) is added! (3) *Rigorous Esseen smoothing proof* (Bobkov, Chistyakov, and Götze (2023, Proposition 3.2.1), Bobkov, Chistyakov, and Götze (2023, Proposition 4.7.1), Bobkov, Chistyakov, and Götze (2023, Proposition 4.8.1), Bobkov, Chistyakov, and Götze (2023, Proposition 4.8.2), and Bobkov, Chistyakov, and Götze (2023, Proposition 20.2.1)): Let $P _ {2}(x) := \Phi(x) - [n^{-1/2}\frac{\kappa _ {3}}{6}He _ {2}(x) + n^{-1}(\frac{\kappa _ {4}}{24}He _ {3}(x) + \frac{\kappa _ {3}^{2}}{72}He _ {5}(x))]\phi(x)$. By part 4 of Theorem 5.25 and `Result (9.8 Gaussian Hermite transform)` at $z = i t$, $P _ {2}$ has Fourier-Stieltjes transform $g _ {4}(t) = e^{-t^{2}/2}[1 + n^{-1/2}\frac{\kappa _ {3}}{6}(it)^{3} + n^{-1}\lbrace\frac{\kappa _ {4}}{24}(it)^{4} + \frac{\kappa _ {3}^{2}}{72}(it)^{6}\rbrace]$ and $\sup _ {x} \vert P _ {2}'(x)\vert \le A \lt \infty$. Applying Esseen's smoothing inequality (Bobkov, Chistyakov, and Götze (2023, Proposition 3.2.1)) at $T _ {n} = \epsilon^{-1}n$ (${\epsilon \gt 0}$ arbitrary) gives $\sup _ {x \in ℝ} \vert G _ {n}(x) - P _ {2}(x)\vert \le \int _ {-T _ {n}}^{T _ {n}} \vert\frac{\varphi _ {Z _ {n}}(t) - g _ {4}(t)}{t}\vert\thinspace dt + \frac{2\pi^{2}A\epsilon}{n}$. On $\vert t\vert \le \delta _ {0}\sqrt{n}$ ($\delta _ {0} \gt 0$ small), the fourth-order Peano Taylor expansion $\log\varphi _ {Y _ {1}}(u) = -\frac{u^{2}}{2} + \frac{\kappa _ {3}}{6}(iu)^{3} + \frac{\kappa _ {4}}{24}(iu)^{4} + o(\vert u\vert^{4})$ under $𝔼[Y _ {1}^{4}] \lt \infty$ (sharpened to $O(\vert u\vert^{5})$ on $\vert t\vert \le c _ {0}\sqrt{n}$ when $𝔼\vert Y _ {1}\vert^{5} \lt \infty$ by Bobkov, Chistyakov, and Götze (2023, Proposition 4.8.2)) gives $\vert\varphi _ {Z _ {n}}(t) - g _ {4}(t)\vert \le \eta _ {n}(t/\sqrt{n})n^{-1}(\vert t\vert^{4} + \vert t\vert^{6})e^{-t^{2}/4}$ with Bounded Convergence yielding $\int _ {\vert t\vert \le \delta _ {0}\sqrt{n}} \vert\frac{\varphi _ {Z _ {n}}(t) - g _ {4}(t)}{t}\vert\thinspace dt = o(n^{-1})$ (and $O(n^{-3/2})$ under $𝔼\vert Y _ {1}\vert^{5} \lt \infty$ at $T _ {n} = n^{3/2}$). On $\delta _ {0}\sqrt{n} \lt \vert t\vert \le \epsilon^{-1}n$, Cramér's condition implies $\rho := \sup _ {\vert u\vert \ge \delta _ {0}} \vert\varphi _ {Y _ {1}}(u)\vert \lt 1$, so $\vert\varphi _ {Z _ {n}}(t)\vert = \vert\varphi _ {Y _ {1}}(t/\sqrt{n})\vert^{n} \le \rho^{n}$ and $\int _ {\delta _ {0}\sqrt{n} \lt \vert t\vert \le \epsilon^{-1}n} \frac{\vert\varphi _ {Z _ {n}}(t)\vert + \vert g _ {4}(t)\vert}{\vert t\vert}\thinspace dt \le 2\rho^{n}\log(\frac{\sqrt{n}}{\epsilon\delta _ {0}}) + O(e^{-\delta _ {0}^{2}n/4}) = o(n^{-1})$; letting ${\epsilon \downarrow 0}$ proves $\sup _ {x \in ℝ} \vert G _ {n}(x) - P _ {2}(x)\vert = o(n^{-1})$.

**Note.** The MGF derivation starts on folio 184, continues on folio 185 and ends immediately before Section 9.9. Section 2.24 supplies the cumulant generating function and Section 5.10 supplies the Hermite polynomials. Footnotes 2 and 3 on folio 184 define even and odd functions. Section 9.8 Edgeworth Expansion for the Sample Mean. Source passage: Ch_09/Ch_09.md, lines 245-245, 247-253, 257-259; proof lines 261-303; manuscript p. 184.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9) (2) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/EdgeworthSampleMean.lean#L1944-L2111). Also: [`result_9_8_edgeworth_expansion_sample_mean_centralMoment`](../../../lean/Hansen_PSE/Ch09/EdgeworthSampleMean.lean#L2113-L2142), [`result_9_8_edgeworth_expansion_sample_mean_cgf`](../../../lean/Hansen_PSE/Ch09/EdgeworthSampleMean.lean#L2144-L2175)
