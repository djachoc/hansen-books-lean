[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Theorem 18.5

**Depends on:** Definition (18.2 sample average function), Definition (18.2 normalized sample average process), Definition 18.7, Definition (18.6 bracketing integral)

**Regime.** i.i.d. normalized sample average process nu_n(theta); local L_2 modulus bound (E[sup\_{&#124;&#124;theta - theta_1&#124;&#124; < delta} &#124;&#124;g(X, theta) - g(X, theta_1)&#124;&#124;^2])^{1/2} <= C * delta^psi for all delta > 0 and theta_1 in Theta with C < inf and 0 < psi < inf

**Delivers.** finiteness of the bracketing integral J\_[](delta, L_2) and asymptotic equicontinuity of nu_n(theta)

**Statement.**
**Theorem 18.5** Suppose that for all ${\delta\gt0}$ and all $\theta _ {1} \in \Theta$,

$$
    \left(𝔼\left[\sup _ {\left\Vert\theta-\theta _ {1}\right\Vert\lt\delta}\left\Vert g(X, \theta)-g\left(X, \theta _ {1}\right)\right\Vert^{2}\right]\right)^{1 / 2} \leq C \delta^{\psi} \qquad (18.7)
$$

for some $C\lt\infty$ and ${0\lt\psi\lt\infty}$. Then $J _ {[]}\left(\delta, L _ {2}\right)\lt\infty$ and $\nu _ {n}(\theta)$ is asymptotically equicontinuous.

**Referenced equations:**

$$
    \nu _ {n}(\theta)=\sqrt{n}\left(\bar{g} _ {n}(\theta)-𝔼\left[\bar{g} _ {n}(\theta)\right]\right)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\left(g\left(X _ {i}, \theta\right)-𝔼\left[g\left(X _ {i}, \theta\right)\right]\right) \qquad (18.2)
$$

**Proof.** Not proved in source. The book says: "See Theorem 5 of Andrews (1994)."

**Note (addendum).** Mathematical completion (omitted proof of Theorem 18.5 and missing boundedness hypothesis): (1) *Missing hypotheses and counterexample*: Assume $X _ {1}, \dots, X _ {n}$ are i.i.d., $\Theta \subset ℝ^{k}$ is **bounded** (say $\Theta \subset [-R, R]^{k}$ with $R \lt \infty$), $𝔼\Vert g(X _ {1}, \theta _ {0})\Vert^{2} \lt \infty$ for at least one $\theta _ {0} \in \Theta$, and for each $\theta _ {1} \in \Theta$ and ${\delta \gt 0}$ the local oscillation $M _ {\theta _ {1}, \delta}(x) := \sup _ {\theta \in \Theta : \Vert\theta - \theta _ {1}\Vert \lt \delta}\Vert g(x, \theta) - g(x, \theta _ {1})\Vert$ is Borel measurable (or bounded by a measurable majorant satisfying (18.7)); compare Andrews (1994, Theorem 5), van der Vaart (1998, Example 19.7), and Kosorok (2008, Theorem 9.23). Without boundedness of $\Theta$, the theorem is false: for $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, unbounded $\Theta = ℝ$, and $g(x, \theta) = \sin(\theta x)/(1 + \vert x\vert)$, $\vert g(x, \theta) - g(x, \theta _ {1})\vert \le \vert\theta - \theta _ {1}\vert$ satisfies (18.7) globally with $C = 1$ and $\psi = 1$ (and $\vert g\vert \le 1$), yet by the Riemann-Lebesgue lemma $d _ {2}(2^{j}, 2^{m}) \to (𝔼[(1 + \vert X _ {1}\vert)^{-2}])^{1/2} =: c _ {0} \gt 0$ as $j \ne m \to \infty$, forcing $D _ {2}(c _ {0}/2, P) = N _ {[]}(c _ {0}/4, L _ {2}) = \infty$ and $J _ {[]}(\delta, L _ {2}) = \infty$. (2) *Complete proof under bounded* $\Theta \subset [-R, R]^{k}$: Treat scalar $g$ (for $g \in ℝ^{d}$, apply coordinatewise). First, setting $\delta _ {0} = 2R\sqrt{k} + 1$ gives $\vert g(x, \theta)\vert \le \vert g(x, \theta _ {0})\vert + M _ {\theta _ {0}, \delta _ {0}}(x) \in L _ {2}(P)$, so $g(\cdot, \theta) \in L _ {2}(P)$ for all $\theta \in \Theta$. Fix any ${\epsilon \gt 0}$ and set $\delta = (\epsilon/(2C))^{1/\psi} \gt 0$, so $2C\delta^{\psi} = \epsilon$. Partition $[-R, R]^{k}$ into $m^{k}$ subcubes of side length ${2}R/m$ with $m = \lfloor 2R\sqrt{k}/\delta \rfloor + 1$, so every subcube has Euclidean diameter $2R\sqrt{k}/m \lt \delta$. In each of the $K \le m^{k}$ subcubes that intersect $\Theta$, pick a representative $\theta _ {j} \in \Theta$ and define $\ell _ {j}(x) := g(x, \theta _ {j}) - M _ {\theta _ {j}, \delta}(x) \in L _ {2}(P)$ and $u _ {j}(x) := g(x, \theta _ {j}) + M _ {\theta _ {j}, \delta}(x) \in L _ {2}(P)$. Every $\theta \in \Theta$ in the $j$-th cell satisfies $\Vert\theta - \theta _ {j}\Vert \lt \delta$, hence $\ell _ {j}(x) \le g(x, \theta) \le u _ {j}(x)$ for all $x \in 𝒳$ and $\Vert u _ {j}(X _ {1}) - \ell _ {j}(X _ {1})\Vert _ {2} = 2\Vert M _ {\theta _ {j}, \delta}(X _ {1})\Vert _ {2} \le 2C\delta^{\psi} = \epsilon$. Thus $N _ {[]}(\epsilon, L _ {2}) \le (\lfloor 2R\sqrt{k}(2C)^{1/\psi}\epsilon^{-1/\psi} \rfloor + 1)^{k} = O(\epsilon^{-k/\psi})$ as ${\epsilon \downarrow 0}$, which is polynomial in $\epsilon^{-1}$, so `Definition (18.6 bracketing integral)` gives $J _ {[]}(\delta _ {1}, L _ {2}) \lt \infty$ for all $\delta _ {1} \gt 0$. Theorem 18.4 then gives $d _ {2}$-asymptotic equicontinuity of $\nu _ {n}(\theta)$, and because (18.7) implies $d _ {2}(\theta _ {1}, \theta _ {2}) \le C\Vert\theta _ {1} - \theta _ {2}\Vert^{\psi}$ (letting $\delta \downarrow \Vert\theta _ {1} - \theta _ {2}\Vert$), $\Vert\theta _ {1} - \theta _ {2}\Vert \le \tilde{\delta}$ implies $d _ {2}(\theta _ {1}, \theta _ {2}) \le C\tilde{\delta}^{\psi}$, yielding Euclidean asymptotic equicontinuity as well; for the direct M-estimator asymptotic normality consumer of Theorem 18.5, see `hansen_2022_econometrics :: Theorem 22.5`.

**Note.** Section 18.7 Conditions for Asymptotic Equicontinuity. Source passage: Ch_18/Ch_18.md, lines 289-295; manuscript p. 366.

**Note (references).** (1) Andrews, Donald W.K. (1994): “Empirical process methods in econometrics”, in *Handbook of Econometrics*, *Volume 4*, ch 37. Robert F. Engle and Daniel L. McFadden, eds., 2247-2294, Elsevier. · [DOI 10.1016/S1573-4412(05)80006-6](https://doi.org/10.1016/S1573-4412%2805%2980006-6) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch18/EntropyAndAndrewsClasses.lean#L208-L344). Also: [`theorem_18_5_euclidean`](../../../lean/Hansen_PSE/Ch18/EntropyAndAndrewsClasses.lean#L346-L397)
