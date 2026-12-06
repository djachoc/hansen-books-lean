[Probability and Statistics: records](../README.md) / [`ch18`](../ch18.md) / part 3 of 3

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

---

### Definition 18.8

**Depends on:** Definition (18.2 sample average function)

**Statement.**
**Definition 18.8** The function $g(x, \theta)$ is **Lipschitz-continuous** over $\theta \in \Theta$ if for some $B(x)$ such that $𝔼\left[B(X)^{2}\right]\lt$ $\infty$,

$$
    \left\Vert g\left(x, \theta _ {1}\right)-g\left(x, \theta _ {2}\right)\right\Vert \leq B(x)\left\Vert\theta _ {1}-\theta _ {2}\right\Vert
$$

for all $x \in 𝒳$ and all $\theta _ {1}, \theta _ {2} \in \Theta$.

**Note (addendum).** Mathematical completion: Well-posedness requires $B : 𝒳 \to [0, \infty)$ to be Borel measurable. For the commentary's deduction of (18.7) and asymptotic equicontinuity via Theorem 18.5 (compare van der Vaart (1998, Example 19.7) and Kosorok (2008, Theorem 9.23)), note that continuity of $\theta \mapsto g(x, \theta)$ makes $\sup _ {\theta \in \Theta : \Vert\theta - \theta _ {1}\Vert \lt \delta}\Vert g(x, \theta) - g(x, \theta _ {1})\Vert$ measurable (bounded directly by the measurable majorant $\delta B(x){}$), and one must additionally assume $\Theta \subset ℝ^{k}$ is bounded and $𝔼\Vert g(X _ {1}, \theta _ {0})\Vert^{2} \lt \infty$ for some $\theta _ {0} \in \Theta$ (which yields the square-integrable envelope $G(x) = \Vert g(x, \theta _ {0})\Vert + \mathop{\mathrm{diam}}\nolimits(\Theta)B(x) \in L _ {2}(P)$; on unbounded $\Theta = ℝ$, $g(x, \theta) = \sin(\theta x)/(1 + \vert x\vert)$ satisfies Definition 18.8 with $B(x) \equiv 1$ yet fails Theorem 18.5). For smooth M-estimation asymptotic normality under Lipschitz score derivatives, see `hansen_2022_econometrics :: Theorem 22.4`.

**Note.** The paragraph immediately following the definition notes that any Lipschitz-continuous function satisfies (18.7) with $C = \Vert B(X)\Vert _ {2}$ and $\psi = 1$, and therefore has asymptotically equicontinuous normalized averages by Theorem 18.5. Section 18.7 Conditions for Asymptotic Equicontinuity. Source passage: Ch_18/Ch_18.md, lines 301-307; manuscript p. 366.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Theorem 18.6

**Depends on:** Definition (18.2 sample average function), Definition (18.2 normalized sample average process), Definition 18.2, Definition 18.7, Definition (18.6 uniform covering integral), Definition 18.8

**Regime.** i.i.d. normalized sample average process nu_n(theta); square-integrable envelope E[G(X)^2] < inf; g(x, theta) is Lipschitz-continuous, a finite-total-variation function of a single index theta'psi(x), or built from these by addition, multiplication, min, max, and composition

**Delivers.** finiteness of the uniform covering integral J_2(delta) and asymptotic equicontinuity of nu_n(theta)

**Statement.**
**Theorem 18.6** Suppose that $𝔼\left[G(X)^{2}\right]\lt\infty$, and either

1. $g(x, \theta)$ is Lipschitz-continuous,

2. $g(x, \theta)=h\left(\theta^{\prime} \psi(x)\right)$ where $h(u)$ has finite total variation,
   or

3. $g(x, \theta)$ is a combination of functions of the form in parts 1 and 2 obtained by addition, multiplication, minimum, maximum, and composition.

Then $J _ {2}(\delta)\lt\infty$ and $\nu _ {n}(\theta)$ is asymptotically equicontinuous.

**Referenced equations:**

$$
    \nu _ {n}(\theta)=\sqrt{n}\left(\bar{g} _ {n}(\theta)-𝔼\left[\bar{g} _ {n}(\theta)\right]\right)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\left(g\left(X _ {i}, \theta\right)-𝔼\left[g\left(X _ {i}, \theta\right)\right]\right) \qquad (18.2)
$$

**Proof.** Not proved in source. The book says: "See Theorems 2 and 3 of Andrews (1994). For a broader list of allowed combinations see Theorem 2.6.18 of van der Vaart (1998)."

**Note (addendum).** Mathematical completion (exact regularity conditions and complete step-by-step proof of Theorem 18.6): (1) *Missing regularity hypotheses, bibliography slip, and counterexample*: Note first that 'Theorem 2.6.18 of van der Vaart (1998)' in the commentary is a citation slip for 1st-edition van der Vaart and Wellner (1996, Lemma 2.6.18), which appears in the 2nd edition as van der Vaart and Wellner (2023, Lemma 2.6.20) (and Kosorok (2008, Lemma 9.9)). Assume $X _ {1}, \dots, X _ {n}$ are i.i.d., $\lbrace g(\cdot, \theta) : \theta \in \Theta\rbrace$ is pointwise separable ($P$-measurable), and asymptotic equicontinuity is with respect to $d _ {2}$ on $\Theta$ via Theorem 18.4 (in companion nonsmooth M-estimation `hansen_2022_econometrics :: Theorem 22.6` and quantile regression `hansen_2022_econometrics :: Theorem 24.4`, local Euclidean stochastic equicontinuity at $\theta _ {0}$ additionally uses mean-square continuity $\lim _ {\theta \to \theta _ {0}}d _ {2}(\theta, \theta _ {0}) = 0$). Three part-specific hypotheses from Andrews (1994, Theorem 2) and Andrews (1994, Theorem 3) are omitted: (i) In part 1, $\Theta \subset ℝ^{k}$ must be **bounded** ($\Theta \subset [-R, R]^{k}$) and $J _ {2}(\delta)$ must be formed with the augmented envelope $G^{\ast}(x) := \max(G(x), B(x)) \in L _ {2}(P)$—otherwise, even on compact $\Theta = [0, 1]$ with $X _ {1} \sim \mathrm{N}(0, 1)$, $g(x, \theta) = \sin(\theta x)$, $B(x) = \vert x\vert \in L _ {2}(P)$, and $G(x) \equiv 1$, evaluating at $Q _ {M} = \mathrm{Uniform}[M, 2M]$ gives $\Vert G\Vert _ {Q _ {M}, 2} = 1$ while $\lbrace\sin(2\pi l X/M)\rbrace _ {1 \le l \le \lfloor M/(2\pi) \rfloor}$ in $\Theta = [0, 1]$ are pairwise separated by $d _ {Q _ {M}, 2} = 1$, forcing $N _ {2}(1/2) = \infty$ and $J _ {2}(\delta) = \infty$ unless $G^{\ast}$ dominates $B$. (ii) In part 2, $\psi : 𝒳 \to ℝ^{k}$ must be Borel measurable and $h : ℝ \to ℝ$ must have finite total variation $V(h) := \sup _ {u _ {0} \lt \dots \lt u _ {m}}\sum _ {j=1}^{m}\vert h(u _ {j}) - h(u _ {j-1})\vert \lt \infty$ (giving constant envelope $G^{\ast} := \vert h(0)\vert + V(h) \lt \infty$). (iii) In part 3, products $g _ {1}g _ {2}$ require a square-integrable product envelope $G^{\ast} \ge G _ {1}G _ {2}$ with $𝔼[G _ {1}(X _ {1})^{2}G _ {2}(X _ {1})^{2}] \lt \infty$, and compositions $\phi(g _ {1}, \dots, g _ {m})$ require $\phi : ℝ^{m} \to ℝ$ to be globally Lipschitz, $\vert\phi(u) - \phi(v)\vert \le L\Vert u - v\Vert$ (arbitrary continuous compositions fail to preserve finite uniform entropy). (2) *Step-by-step derivation*: **(Part 1 — Lipschitz class)**: Under $G^{\ast} = \max(G, B)$ on $\Theta \subset [-R, R]^{k}$, for any $Q$ with $0 \lt \Vert G^{\ast}\Vert _ {Q, 2} \lt \infty$ and any ${\epsilon \gt 0}$, partitioning $[-R, R]^{k}$ into $M^{k}$ subcubes of Euclidean diameter $\lt \epsilon$ with $M = \lfloor 2R\sqrt{k}/\epsilon \rfloor + 1$ and picking one representative $\theta _ {j} \in \Theta$ per nonempty cell gives $d _ {Q, 2}(\theta, \theta _ {j}) \le \Vert B\Vert _ {Q, 2}\Vert\theta - \theta _ {j}\Vert \lt \epsilon\Vert G^{\ast}\Vert _ {Q, 2}$, so $N _ {2}^{(G^{\ast})}(\epsilon) \le (\lfloor 2R\sqrt{k}/\epsilon \rfloor + 1)^{k} = O(\epsilon^{-k})$ and $J _ {2}^{(G^{\ast})}(\delta) \lt \infty$. **(Part 2 — Single-index bounded-variation class; Nolan and Pollard (1987, Lemma 22))**: First, the linear-index class $ℒ := \lbrace x \mapsto \theta^{\prime}\psi(x) : \theta \in ℝ^{k}\rbrace$ is a vector space of dimension $\le k$ and is VC-subgraph of index $V(ℒ) \le k + 2$ (van der Vaart and Wellner (2023, Lemma 2.6.16) [1st ed. van der Vaart and Wellner (1996, Lemma 2.6.15)] and Kosorok (2008, Lemma 9.6)): for any $m = k + 2$ points $(x _ {1}, t _ {1}), \dots, (x _ {m}, t _ {m}) \in 𝒳 \times ℝ$, as $f$ varies over $ℒ$ the vectors $(f(x _ {1}) - t _ {1}, \dots, f(x _ {m}) - t _ {m})^{\prime}$ lie in a subspace $H \subset ℝ^{m}$ of dimension $\le k + 1 \lt m$, so choosing $0 \ne a \in H^{\perp}$ with $\lbrace i : a _ {i} \gt 0\rbrace \ne \emptyset$ gives $\sum _ {a _ {i} \gt 0}a _ {i}(f(x _ {i}) - t _ {i}) = \sum _ {a _ {i} \lt 0}(-a _ {i})(f(x _ {i}) - t _ {i})$, making it impossible for $\lbrace i : t _ {i} \lt f(x _ {i})\rbrace$ to equal $\lbrace i : a _ {i} \gt 0\rbrace$ (else LHS ${\gt 0 \ge}$ RHS). Second, by Jordan's decomposition, $h(u) = h _ {+}(u) - h _ {-}(u)$ where $h _ {+}(u) := h(-\infty) + \sup _ {u _ {0} \lt \dots \lt u _ {r} = u}\sum _ {j=1}^{r}\max(0, h(u _ {j}) - h(u _ {j-1}))$ and $h _ {-}(u) := h _ {+}(u) - h(u)$ are bounded nondecreasing functions ($\vert h _ {\pm}\vert \le \vert h(0)\vert + V(h){}$). For any nondecreasing $\varphi : ℝ \to ℝ$, $\varphi \circ ℒ$ remains VC-subgraph of index $\le k + 2$ (van der Vaart and Wellner (2023, Lemma 2.6.20) and Kosorok (2008, Lemma 9.9)): if $\varphi \circ f _ {1}, \dots, \varphi \circ f _ {2^{m}}$ shattered $(x _ {1}, t _ {1}), \dots, (x _ {m}, t _ {m})$, setting $s _ {i} := \max\lbrace f _ {\ell}(x _ {i}) : 1 \le \ell \le 2^{m},\mkern5mu \varphi(f _ {\ell}(x _ {i})) \le t _ {i}\rbrace$ would give $s _ {i} \lt f _ {\ell}(x _ {i}) \iff t _ {i} \lt \varphi(f _ {\ell}(x _ {i}))$ for all $i, \ell$, so $f _ {1}, \dots, f _ {2^{m}}$ would shatter $(x _ {1}, s _ {1}), \dots, (x _ {m}, s _ {m})$, impossible for $m = k + 2$. Theorem 18.7 then gives polynomial uniform covering numbers for $h _ {+}(\theta^{\prime}\psi)$ and $h _ {-}(\theta^{\prime}\psi)$, and Part 3 covers their difference. **(Part 3 — Algebraic, lattice, and Lipschitz permanence; Kosorok (2008, Lemma 9.13), Kosorok (2008, Theorem 9.15), Kosorok (2008, Lemma 9.17), and van der Vaart and Wellner (2023, Theorem 2.10.22) [1st ed. van der Vaart and Wellner (1996, Theorem 2.10.20)])**: Let $ℱ _ {1}, \dots, ℱ _ {m}$ satisfy $J _ {2}^{(G _ {r})}(2, ℱ _ {r}) \lt \infty$ with envelopes $G _ {1}, \dots, G _ {m}$. (a) *Lipschitz composition, sums, min, and max*: If $\vert\phi(u) - \phi(v)\vert^{2} \le L^{2}\sum _ {r=1}^{m}(u _ {r} - v _ {r})^{2}$ on $ℝ^{m}$ (which includes $u _ {1} + u _ {2}$ with $L = \sqrt{2}$ and $\max(u _ {1}, u _ {2}), \min(u _ {1}, u _ {2})$ with $L = 1$ since $\vert\max(u _ {1}, u _ {2}) - \max(v _ {1}, v _ {2})\vert \le \max(\vert u _ {1} - v _ {1}\vert, \vert u _ {2} - v _ {2}\vert){}$), fix $f _ {0} = (f _ {0, 1}, \dots, f _ {0, m}) \in ℱ _ {1} \times \dots \times ℱ _ {m}$ and envelope $H := \vert\phi(f _ {0})\vert + L\sum _ {r=1}^{m}(\vert f _ {0, r}\vert + G _ {r}) \in L _ {2}(P)$ (or $H = G _ {1} + G _ {2}$ directly for ${\pm, \wedge, \vee}$). For any $Q$ with $0 \lt \Vert H\Vert _ {Q, 2} \lt \infty$, picking $(\epsilon/2)\Vert G _ {r}\Vert _ {Q, 2}$-covers of each $ℱ _ {r}$ (a single center suffices if $\Vert G _ {r}\Vert _ {Q, 2} = 0$) gives $\Vert\phi(f) - \phi(\tilde{f})\Vert _ {Q, 2} \le L(\sum _ {r=1}^{m}(\epsilon/2)^{2}\Vert G _ {r}\Vert _ {Q, 2}^{2})^{1/2} \lt \epsilon\Vert H\Vert _ {Q, 2}$, whence $N _ {2}^{(H)}(\epsilon, \phi(ℱ)) \le \prod _ {r=1}^{m}N _ {2}^{(G _ {r})}(\epsilon/2, ℱ _ {r})$ and $\sqrt{\log N _ {2}^{(H)}(\epsilon, \phi(ℱ))} \le \sum _ {r=1}^{m}\sqrt{\log N _ {2}^{(G _ {r})}(\epsilon/2, ℱ _ {r})}$, integrating to $J _ {2}^{(H)}(\delta, \phi(ℱ)) \le 2\sum _ {r=1}^{m}J _ {2}^{(G _ {r})}(\delta/2, ℱ _ {r}) \lt \infty$. (b) *Products* $ℱ _ {1}\cdot ℱ _ {2}$ *under envelope* $G _ {1}G _ {2} \in L _ {2}(P)$: For any $Q$ with $0 \lt \Vert G _ {1}G _ {2}\Vert _ {Q, 2} \lt \infty$ (so $\Vert G _ {1}\Vert _ {Q, 2}, \Vert G _ {2}\Vert _ {Q, 2} \gt 0$), define tilted probability measures $dQ _ {1} := G _ {2}^{2}\thinspace dQ/\Vert G _ {2}\Vert _ {Q, 2}^{2}$ and $dQ _ {2} := G _ {1}^{2}\thinspace dQ/\Vert G _ {1}\Vert _ {Q, 2}^{2}$ (if $\Vert G _ {r}\Vert _ {Q, 2} = \infty$, approximate $Q$ by finitely supported empirical measures $ℙ _ {n}$ or replace $G _ {2}$ by $G _ {2} \wedge M$ and let $M \to \infty$). Because $\Vert(f _ {1} - \tilde{f} _ {1})G _ {2}\Vert _ {Q, 2}/\Vert G _ {1}G _ {2}\Vert _ {Q, 2} = \Vert f _ {1} - \tilde{f} _ {1}\Vert _ {Q _ {1}, 2}/\Vert G _ {1}\Vert _ {Q _ {1}, 2}$ and $\vert f _ {1}f _ {2} - \tilde{f} _ {1}\tilde{f} _ {2}\vert \le \vert f _ {1} - \tilde{f} _ {1}\vert G _ {2} + G _ {1}\vert f _ {2} - \tilde{f} _ {2}\vert$, pairing an $(\epsilon/2)\Vert G _ {1}\Vert _ {Q _ {1}, 2}$-cover of $ℱ _ {1}$ in $L _ {2}(Q _ {1})$ with an $(\epsilon/2)\Vert G _ {2}\Vert _ {Q _ {2}, 2}$-cover of $ℱ _ {2}$ in $L _ {2}(Q _ {2})$ yields $\Vert f _ {1}f _ {2} - \tilde{f} _ {1}\tilde{f} _ {2}\Vert _ {Q, 2} \lt \epsilon\Vert G _ {1}G _ {2}\Vert _ {Q, 2}$; thus $N _ {2}^{(G _ {1}G _ {2})}(\epsilon, ℱ _ {1}\cdot ℱ _ {2}) \le N _ {2}^{(G _ {1})}(\epsilon/2, ℱ _ {1})\thinspace N _ {2}^{(G _ {2})}(\epsilon/2, ℱ _ {2})$ and $J _ {2}^{(G _ {1}G _ {2})}(\delta) \le 2J _ {2}^{(G _ {1})}(\delta/2) + 2J _ {2}^{(G _ {2})}(\delta/2) \lt \infty$, so Theorem 18.4 delivers $d _ {2}$-asymptotic equicontinuity.

**Note.** In the literature pointer following the theorem, 'Theorem 2.6.18 of van der Vaart (1998)' is a printed cross-reference slip for Lemma 2.6.18 of van der Vaart and Wellner (1996). Section 18.7 Conditions for Asymptotic Equicontinuity. Source passage: Ch_18/Ch_18.md, lines 315-324; manuscript p. 366.

**Note (references).** (1) Andrews, Donald W.K. (1994): “Empirical process methods in econometrics”, in *Handbook of Econometrics*, *Volume 4*, ch 37. Robert F. Engle and Daniel L. McFadden, eds., 2247-2294, Elsevier. · [DOI 10.1016/S1573-4412(05)80006-6](https://doi.org/10.1016/S1573-4412%2805%2980006-6) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (4) Nolan, D. and Pollard, D. (1987). "U-processes: rates of convergence." The Annals of Statistics, 15(2), 780-799. · [DOI 10.1214/aos/1176350374](https://doi.org/10.1214/aos/1176350374) (5) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4) (6) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256) (7) van der Vaart, Aad W. and Jon A. Wellner (1996): *Weak Convergence and Empirical Processes*, Springer. · [DOI 10.1007/978-1-4757-2545-2](https://doi.org/10.1007/978-1-4757-2545-2)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch18/EntropyAndAndrewsClasses.lean#L2170-L2212). Also: [`theorem_18_6_part1`](../../../lean/Hansen_PSE/Ch18/EntropyAndAndrewsClasses.lean#L1742-L1846), [`theorem_18_6_part2`](../../../lean/Hansen_PSE/Ch18/EntropyAndAndrewsClasses.lean#L1848-L1945), [`theorem_18_6_part3_lipschitz`](../../../lean/Hansen_PSE/Ch18/EntropyAndAndrewsClasses.lean#L1947-L1969), [`theorem_18_6_part3_add_min_max`](../../../lean/Hansen_PSE/Ch18/EntropyAndAndrewsClasses.lean#L1971-L2079), [`theorem_18_6_part3_mul`](../../../lean/Hansen_PSE/Ch18/EntropyAndAndrewsClasses.lean#L2081-L2113)

---

### Definition (18.7 Vapnik-Cervonenkis class)

**Depends on:** Definition 18.3

**Statement.**
A broad class of functions which satisfy finite uniform covering are called **Vapnik-Červonenkis (VC)**.
The theory of VC classes is combinatorial. For details see Chapter 3 of Pollard (1998), Chapter 2.6 of van der Vaart and Wellner (1996), or Chapter 19 of van der Vaart. Essentially, VC classes are sufficiently broad to include most applications of interest.

**Note (printed slip).** The literature pointer prints 'Chapter 3 of Pollard (1998)'; the chapter's Pollard reference is Pollard (1990).

**Note (addendum).** Mathematical completion: Because the text omits the formal combinatorial definition (and prints 'Pollard (1998)' and bare 'van der Vaart' for Pollard (1990) / Pollard (1984) and van der Vaart (1998)), we record it for formalization (see van der Vaart and Wellner (2023, Section 2.6.1), van der Vaart and Wellner (2023, Section 2.6.2), and Kosorok (2008, Lemma 9.8)): a collection $𝒞$ of subsets of a set $𝒵$ *shatters* a finite subset $F \subset 𝒵$ of size $n$ if $\lbrace C \cap F : C \in 𝒞\rbrace$ equals the full power set $2^{F}$ (all $2^{n}$ subsets of $F$), and $𝒞$ is a *VC class of sets* if its *VC-index* $V(𝒞) := \inf\lbrace n \ge 1 : \text{no } F \subset 𝒵 \text{ with } \vert F\vert = n \text{ is shattered by } 𝒞\rbrace$ is finite. Its *VC-dimension* is $d _ {\mathrm{VC}}(𝒞) := V(𝒞) - 1$ (note the indexing convention across references: van der Vaart (1998, Lemma 19.15) and Kosorok (2008, Theorem 9.3) write $V(𝒞)$ for the VC-index, whereas 2nd-edition van der Vaart and Wellner (2023, Corollary 2.6.3) and van der Vaart and Wellner (2023, Theorem 2.6.7) redefine $V(𝒞)$ directly as the VC-dimension $d _ {\mathrm{VC}}(𝒞){}$). A class $ℱ = \lbrace g(\cdot, \theta) : \theta \in \Theta\rbrace$ of Borel-measurable real-valued functions on $𝒳$ is a *VC(-subgraph) class of functions* of VC-index $V(ℱ) := V(𝒞 _ {ℱ}) \lt \infty$ (and VC-dimension $v = V(ℱ) - 1$) if its collection of open subgraphs $𝒞 _ {ℱ} := \lbrace\lbrace(x, t) \in 𝒳 \times ℝ : t \lt g(x, \theta)\rbrace : \theta \in \Theta\rbrace$ is a VC class of subsets of $𝒳 \times ℝ$.

**Note.** Section 18.7 Conditions for Asymptotic Equicontinuity. Source passage: Ch_18/Ch_18.md, lines 328-329; manuscript p. 367.

**Note (references).** (1) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (2) Pollard, David (1984): *Convergence of Stochastic Processes*, Springer. · [DOI 10.1007/978-1-4612-5254-2](https://doi.org/10.1007/978-1-4612-5254-2) (3) Pollard, David (1990): *Empirical Processes: Theory and Applications*, Institute of Mathematical Statistics. · [DOI 10.1214/cbms/1462061091](https://doi.org/10.1214/cbms/1462061091) (4) Pollard, David (1990): *Empirical Processes: Theory and Applications*, NSF-CBMS Regional Conference Series in Probability and Statistics, Volume 2, Institute of Mathematical Statistics and American Statistical Association. · [DOI 10.1214/cbms/1462061091](https://doi.org/10.1214/cbms/1462061091) (5) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4) (6) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256) (7) van der Vaart, Aad W. and Jon A. Wellner (1996): *Weak Convergence and Empirical Processes*, Springer. · [DOI 10.1007/978-1-4757-2545-2](https://doi.org/10.1007/978-1-4757-2545-2)

---

### Theorem 18.7

**Depends on:** Definition (18.2 sample average function), Definition (18.2 normalized sample average process), Definition 18.2, Definition 18.7, Definition (18.6 uniform covering integral), Definition (18.7 Vapnik-Cervonenkis class)

**Regime.** i.i.d. normalized sample average process nu_n(theta); {g(., theta) : theta in Theta} is a VC class, plus square-integrable envelope E[G(X)^2] < inf for asymptotic equicontinuity

**Delivers.** finiteness of the uniform covering integral J_2(delta) and, under E[G(X)^2] < inf, asymptotic equicontinuity of nu_n(theta) over Theta

**Statement.**
**Theorem 18.7** If $\lbrace g(\cdot, \theta): \theta \in \Theta\rbrace$ is a VC class, then $J _ {2}(\delta)\lt\infty$. If, in addition, $𝔼\left[G(X)^{2}\right]\lt\infty$ then $\nu _ {n}(\theta)$ is asymptotically equicontinuous over $\theta \in \Theta$.

**Referenced equations:**

$$
    \nu _ {n}(\theta)=\sqrt{n}\left(\bar{g} _ {n}(\theta)-𝔼\left[\bar{g} _ {n}(\theta)\right]\right)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\left(g\left(X _ {i}, \theta\right)-𝔼\left[g\left(X _ {i}, \theta\right)\right]\right) \qquad (18.2)
$$

**Proof.** Not proved in source. The book says: "See Lemma 19.15 of van der Vaart (1998)."

**Note (addendum).** Mathematical completion (exact hypotheses and complete self-contained proof of Theorem 18.7): (1) *Exact hypotheses*: Assume $ℱ = \lbrace g(\cdot, \theta) : \theta \in \Theta\rbrace$ is a VC-subgraph class of scalar Borel-measurable functions with finite VC-index $V(ℱ) \lt \infty$ and VC-dimension $v := V(ℱ) - 1 \ge 0$ (`Definition (18.7 Vapnik-Cervonenkis class)`) and Borel-measurable envelope $G : 𝒳 \to [0, \infty)$ (Definition 18.2); for asymptotic equicontinuity of $\nu _ {n}(\theta)$ (with respect to the intrinsic $L _ {2}(P)$ semimetric $d _ {2}$), assume further that $X _ {1}, \dots, X _ {n}$ are i.i.d. with law $P$, $𝔼[G(X _ {1})^{2}] \lt \infty$, and $ℱ$ is pointwise separable ($P$-measurable). If $v = 0$, no singleton in $𝒳 \times ℝ$ is shattered, so $\vert ℱ\vert \le 1$ and $N _ {2}(\epsilon) = 1$; henceforth assume $v \ge 1$. (2) *Step-by-step derivation*: **(Step 1 — Sauer-Shelah shifting lemma; van der Vaart and Wellner (2023, Lemma 2.6.2), van der Vaart and Wellner (2023, Corollary 2.6.3), and Kosorok (2008, Lemma 9.1))**: Let $𝒞$ be any VC set system of VC-dimension $v$ on an $m$-point set $S = \lbrace z _ {1}, \dots, z _ {m}\rbrace$, and put $𝒞 _ {S} := \lbrace C \cap S : C \in 𝒞\rbrace$. Applying down-shifting operators $T _ {i}(A) := A \setminus \lbrace z _ {i}\rbrace$ if $A \setminus \lbrace z _ {i}\rbrace \notin 𝒜$ and $T _ {i}(A) := A$ otherwise ($i = 1, \dots, m$) preserves cardinality $\vert T _ {i}(𝒜)\vert = \vert 𝒜\vert$ and never creates new shattered subsets (if $T _ {i}(𝒜)$ shatters $F \subset S$, then for $z _ {i} \notin F$ already $𝒜$ shatters $F$, while for $z _ {i} \in F$ every $B \subset F \setminus \lbrace z _ {i}\rbrace$ requires both $B$ and $B \cup \lbrace z _ {i}\rbrace$ to be traced in $T _ {i}(𝒜)$, forcing both to have been traced in $𝒜$). Iterating $T _ {1}, \dots, T _ {m}$ produces a down-set $𝒟$ ($A \in 𝒟, B \subset A \implies B \in 𝒟$) with $\vert 𝒟\vert = \vert 𝒞 _ {S}\vert$ that shatters every $A \in 𝒟$; hence $\vert A\vert \le v$ for all $A \in 𝒟$ and $\vert 𝒞 _ {S}\vert \le \sum _ {j=0}^{v}\binom{m}{j}$. For $m \ge v \ge 1$, $\sum _ {j=0}^{v}\binom{m}{j} \le (m/v)^{v}\sum _ {j=0}^{v}\binom{m}{j}(v/m)^{j} \le (m/v)^{v}(1 + v/m)^{m} \le (em/v)^{v}$. **(Step 2 — Random-sample VC-set packing bound)**: Let $\mu$ be any probability measure on $𝒵$, ${0 \lt \epsilon \le 1}$, and $C _ {1}, \dots, C _ {D} \in 𝒞$ ($D \ge 2$) satisfy $\mu(C _ {a} \triangle C _ {b}) \gt \epsilon$ for all $1 \le a \lt b \le D$. Draw $Z _ {1}, \dots, Z _ {m} \stackrel{\mathrm{i.i.d.}}{\sim} \mu$ with $m := \lfloor 2\log(D)/\epsilon \rfloor + 1 \gt 2\log(D)/\epsilon$: for each pair $a \lt b$, $ℙ(\mathbb{1} _ {C _ {a}}(Z _ {i}) = \mathbb{1} _ {C _ {b}}(Z _ {i}) \text{ for all } 1 \le i \le m) = (1 - \mu(C _ {a} \triangle C _ {b}))^{m} \lt (1 - \epsilon)^{m} \le e^{-m\epsilon}$, so by Boole's inequality (part 6 of Theorem 1.2) the probability that some pair agrees on all $m$ draws is at most $\binom{D}{2}e^{-m\epsilon} \lt \frac{1}{2}D^{2}e^{-2\log D} = \frac{1}{2} \lt 1$. Thus some realization $(z _ {1}, \dots, z _ {m})$ separates all $D$ sets, so Step 1 gives $D \le 2^{m} \lt 2^{v}$ if $m \lt v$ and $D \le (em/v)^{v}$ if $m \ge v$; in the latter case, using $\log y = 2\log(y^{1/2}) \le \frac{2}{e}y^{1/2}$ (since $e^{w/e - 1} \ge w/e$ for all $w \gt 0$) gives $D^{1/v} \le \frac{e}{v}(\frac{2\log D}{\epsilon} + 1) = \frac{2e}{\epsilon}\log(D^{1/v}) + \frac{e}{v} \le \frac{4}{\epsilon}D^{1/(2v)} + e$, so $z := D^{1/(2v)} \ge 1$ satisfies $z^{2} \le (\frac{4}{\epsilon} + e)z$, giving the universal polynomial bound $D(\epsilon, \mathbb{1}\lbrace 𝒞\rbrace, L _ {1}(\mu)) \le (\frac{4 + e}{\epsilon})^{2v}$ for all $\epsilon \in (0, 1]$ (sharpened via conditional hypercube variance by Haussler (1995) in van der Vaart and Wellner (2023, Theorem 2.6.4), Kosorok (2008, Theorem 9.2), and Boucheron, Lugosi, and Massart (2013, Lemma 13.6) to $N(\epsilon, \mathbb{1}\lbrace 𝒞\rbrace, L _ {r}(\mu)) \le K(v + 1)(4e)^{v + 1}\epsilon^{-rv}$). **(Step 3 — Subgraph Fubini identity and envelope measure tilting; van der Vaart and Wellner (2023, Theorem 2.6.7), van der Vaart (1998, Lemma 19.15), and Kosorok (2008, Theorem 9.3))**: Fix any Borel probability measure $Q$ on $𝒳$ with $0 \lt \Vert G\Vert _ {Q, 2} \lt \infty$ (whence $0 \lt \Vert G\Vert _ {Q, 1} \le \Vert G\Vert _ {Q, 2} \lt \infty$). Define the tilted probability measure $dR(x) := G(x)\thinspace dQ(x)/\Vert G\Vert _ {Q, 1}$ on $𝒳$ and the product probability measure $d\mu _ {R}(x, t) := (2\Vert G\Vert _ {R, 1})^{-1}\mathbb{1}\lbrace\vert t\vert \le G(x)\rbrace\thinspace dR(x)\thinspace dt$ on $𝒳 \times ℝ$. Because $\vert g(x, \theta)\vert \le G(x)$, Fubini's theorem (Theorem A.23) gives $\Vert g(\cdot, \theta _ {a}) - g(\cdot, \theta _ {b})\Vert _ {R, 1} = \int _ {𝒳}\int _ {-G(x)}^{G(x)}\vert\mathbb{1}\lbrace t \lt g(x, \theta _ {a})\rbrace - \mathbb{1}\lbrace t \lt g(x, \theta _ {b})\rbrace\vert\thinspace dt\thinspace dR(x) = 2\Vert G\Vert _ {R, 1}\thinspace\mu _ {R}(C _ {\theta _ {a}} \triangle C _ {\theta _ {b}})$ for open subgraphs $C _ {\theta} \in 𝒞 _ {ℱ}$; moreover, $\Vert g(\cdot, \theta _ {a}) - g(\cdot, \theta _ {b})\Vert _ {Q, 2}^{2} \le 2\int \vert g(\cdot, \theta _ {a}) - g(\cdot, \theta _ {b})\vert G\thinspace dQ = 2\Vert G\Vert _ {Q, 1}\Vert g(\cdot, \theta _ {a}) - g(\cdot, \theta _ {b})\Vert _ {R, 1}$ and $\Vert G\Vert _ {Q, 1}\Vert G\Vert _ {R, 1} = \int G^{2}\thinspace dQ = \Vert G\Vert _ {Q, 2}^{2}$, whence $\frac{d _ {Q, 2}(\theta _ {a}, \theta _ {b})}{2\Vert G\Vert _ {Q, 2}} \le (\frac{d _ {R, 1}(\theta _ {a}, \theta _ {b})}{2\Vert G\Vert _ {R, 1}})^{1/2} = \mu _ {R}(C _ {\theta _ {a}} \triangle C _ {\theta _ {b}})^{1/2}$. Thus for every $\epsilon \in (0, 2]$, Definition 18.3 and Step 2 yield $N _ {2}(\epsilon\Vert G\Vert _ {Q, 2}, Q) \le D _ {2}((\epsilon/2)\Vert G\Vert _ {Q, 2}, Q) \le D((\epsilon/4)^{2}, \mathbb{1}\lbrace 𝒞 _ {ℱ}\rbrace, L _ {1}(\mu _ {R})) \le (16(4 + e)\epsilon^{-2})^{2v}$ (and $\le K(v + 1)(16e)^{v + 1}\epsilon^{-2v}$ via Haussler's bound), uniformly in $Q$! Taking $\sup _ {Q}$ gives polynomial $N _ {2}(\epsilon)$, so $J _ {2}(\delta) \lt \infty$ by `Definition (18.6 uniform covering integral)` (compare Boucheron, Lugosi, and Massart (2013, Theorem 13.7)), and Theorem 18.4 gives $d _ {2}$-asymptotic equicontinuity when $𝔼[G(X _ {1})^{2}] \lt \infty$; for flagship econometric applications to nonsmooth M-estimators and quantile regression scores $X(\tau - \mathbb{1}\lbrace Y \lt X^{\prime}\beta\rbrace)$ (via half-space VC classes of Kosorok (2008, Lemma 9.12)), see `hansen_2022_econometrics :: Theorem 22.6` and `hansen_2022_econometrics :: Theorem 24.4`.

**Note.** Section 18.7 Conditions for Asymptotic Equicontinuity. Source passage: Ch_18/Ch_18.md, lines 331-331; manuscript p. 367.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Haussler, David (1995): “Sphere packing numbers for subsets of the Boolean n-cube with bounded Vapnik-Chervonenkis dimension,” *Journal of Combinatorial Theory, Series A*, 69, 217-232. · [DOI 10.1016/0097-3165(95)90052-7](https://doi.org/10.1016/0097-3165%2895%2990052-7) (4) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (5) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4) (6) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch18/EntropyAndAndrewsClasses.lean#L413-L431). Also: [`theorem_18_7_part1`](../../../lean/Hansen_PSE/Ch18/EntropyAndAndrewsClasses.lean#L401-L411)

---

### Theorem 18.8

**Depends on:** Definition (18.3 empirical distribution function), Definition (18.6 stochastic process), Definition (18.6 normalized empirical distribution function), Definition 18.6, Definition 18.7, Theorem 18.3, Definition (18.6 bracketing integral), Theorem 18.4, Example (18.4 EDF bracketing and covering numbers), Theorem 8.3, Theorem 8.5

**Regime.** i.i.d. scalar observations X_i with arbitrary distribution function F(theta); no continuity or moment condition

**Delivers.** convergence in distribution of the empirical process nu_n = sqrt(n)*(F_n - F) to a mean-zero Gaussian process with covariance F(theta_1 wedge theta_2) - F(theta_1)*F(theta_2)

**Statement.**
**Theorem 18.8 Donsker**. If $X _ {i}$ are i.i.d. with distribution function $F(\theta)$ then $\nu _ {n} \xrightarrow[d]{ } \nu$ where $\nu$ is a stochastic process whose marginal distributions are $\nu(\theta) \sim \mathrm{N}(0, F(\theta)(1-F(\theta)))$ with covariance function

$$
    𝔼\left[\nu\left(\theta _ {1}\right) \nu\left(\theta _ {2}\right)\right]=F\left(\theta _ {1} \wedge \theta _ {2}\right)-F\left(\theta _ {1}\right) F\left(\theta _ {2}\right) .
$$

**Referenced equations:**

$$
    \nu _ {n}(\theta)=\sqrt{n}\left(F _ {n}(\theta)-F(\theta)\right) . \qquad (18.5)
$$

**Proof.**
First, we verify Condition 1 of Theorem 18.3. For any $\theta$

$$
    \nu _ {n}(\theta)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\left(\mathbb{1}\left\lbrace X _ {i} \leq \theta\right\rbrace-𝔼\left[\mathbb{1}\left\lbrace X _ {i} \leq \theta\right\rbrace\right]\right)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} U _ {i}
$$

where $U _ {i}$ is i.i.d., mean zero, and has variance $F(\theta)(1-F(\theta))$. By the CLT

$$
    \nu _ {n}(\theta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, F(\theta)(1-F(\theta))) \text {. }
$$

For any pair of points $\left(\theta _ {1}, \theta _ {2}\right)$.

$$
    \binom{\nu _ {n}\left(\theta _ {1}\right)}{\nu _ {n}\left(\theta _ {2}\right)}=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\binom{\left(\mathbb{1}\left\lbrace X _ {i} \leq \theta _ {1}\right\rbrace-F\left(\theta _ {1}\right)\right)}{\left(\mathbb{1}\left\lbrace X _ {i} \leq \theta _ {2}\right\rbrace-F\left(\theta _ {2}\right)\right)}=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} U _ {i}
$$

where $U _ {i}$ is i.i.d., mean zero, and has covariance matrix

$$
    𝔼\left[U _ {i} U _ {i}^{\prime}\right]=\left(\begin{array}{cc}
    F\left(\theta _ {1}\right)\left(1-F\left(\theta _ {1}\right)\right) & F\left(\theta _ {1} \wedge \theta _ {2}\right)-F\left(\theta _ {1}\right) F\left(\theta _ {2}\right) \cr
    F\left(\theta _ {1} \wedge \theta _ {2}\right)-F\left(\theta _ {1}\right) F\left(\theta _ {2}\right) & F\left(\theta _ {2}\right)\left(1-F\left(\theta _ {2}\right)\right)
    \end{array}\right) .
$$

Thus by the multivariate CLT

$$
    \binom{\nu _ {n}\left(\theta _ {1}\right)}{\nu _ {n}\left(\theta _ {2}\right)} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0,\left(\begin{array}{cc}
    F\left(\theta _ {1}\right)\left(1-F\left(\theta _ {1}\right)\right) & F\left(\theta _ {1} \wedge \theta _ {2}\right)-F\left(\theta _ {1}\right) F\left(\theta _ {2}\right) \cr
    F\left(\theta _ {1} \wedge \theta _ {2}\right)-F\left(\theta _ {1}\right) F\left(\theta _ {2}\right) & F\left(\theta _ {2}\right)\left(1-F\left(\theta _ {2}\right)\right)
    \end{array}\right)\right) .
$$

This extends to any set of points $\left(\theta _ {1}, \theta _ {2}, \ldots, \theta _ {m}\right)$. Hence Condition 1 is satisfied.

Second, we verify Condition 2 of Theorem 18.3 (asymptotic equicontinuity). From the discussion at the end of Section 18.4 we know that for any distribution function $F(\theta)$ the bracketing numbers satisfy the polynomial rate $N _ {[]}\left(\epsilon, L _ {2}\right) \leq 2 \epsilon^{-2}$. Thus the bracketing integral is finite. By Theorem 18.4, $\nu _ {n}(\theta)$ is asymptotically equicontinuous. This establishes Donsker's theorem.

**Note (addendum).** Mathematical completion: (1) *Uniqueness and Gaussian law of the limit process*: Marginal normality $\nu(\theta) \sim \mathrm{N}(0, F(\theta)(1 - F(\theta)))$ and pairwise covariances alone do not uniquely specify a stochastic process unless $\nu$ is stated to be a **mean-zero Gaussian process**—that is, every finite-dimensional vector $(\nu(\theta _ {1}), \dots, \nu(\theta _ {m}))$ is jointly multivariate normal (interpreting $\mathrm{N}(0, 0)$ as the point mass $\delta _ {0}$ wherever $F(\theta) \in \lbrace0, 1\rbrace$)—realized as a tight Borel random element $\nu = B \circ F$ in $(\ell^{\infty}(ℝ), \rho)$, where $B$ is a standard Brownian bridge on $[0, 1]$ (`Definition (18.8 Brownian bridge)`), with weak convergence understood via outer expectation (Definition 18.6; compare van der Vaart (1998, Theorem 19.3), Billingsley (1999, Theorem 14.3), and the bootstrap counterpart in Kosorok (2008, Theorem 10.4) and `hansen_2022_econometrics :: Definition (10.9 bootstrap distribution)`). (2) *Completing the proof steps*: In the first part, $\mathbb{1}\lbrace X _ {i} \le \theta _ {1}\rbrace\mathbb{1}\lbrace X _ {i} \le \theta _ {2}\rbrace = \mathbb{1}\lbrace X _ {i} \le \theta _ {1} \wedge \theta _ {2}\rbrace$ has expectation $F(\theta _ {1} \wedge \theta _ {2})$, so expanding $𝔼[(\mathbb{1}\lbrace X _ {i} \le \theta _ {1}\rbrace - F(\theta _ {1}))(\mathbb{1}\lbrace X _ {i} \le \theta _ {2}\rbrace - F(\theta _ {2}))]$ gives $F(\theta _ {1} \wedge \theta _ {2}) - F(\theta _ {1})F(\theta _ {2})$. For any $m$ points $(\theta _ {1}, \dots, \theta _ {m}) \in ℝ^{m}$, the i.i.d. bounded vectors $U _ {i} = (\mathbb{1}\lbrace X _ {i} \le \theta _ {1}\rbrace - F(\theta _ {1}), \dots, \mathbb{1}\lbrace X _ {i} \le \theta _ {m}\rbrace - F(\theta _ {m}))^{\prime}$ satisfy $𝔼[U _ {i}] = 0$ and $𝔼\Vert U _ {i}\Vert^{2} \le m \lt \infty$ with positive semidefinite covariance matrix $\Sigma _ {jk} = F(\theta _ {j} \wedge \theta _ {k}) - F(\theta _ {j})F(\theta _ {k})$; for every $𝒂 \in ℝ^{m}$, $n^{-1/2}\sum _ {i=1}^{n}𝒂^{\prime}U _ {i} \xrightarrow{d} \mathrm{N}(0, 𝒂^{\prime}\boldsymbol{\Sigma}𝒂)$ by Theorem 8.3 when $𝒂^{\prime}\boldsymbol{\Sigma}𝒂 \gt 0$ (and equals ${0}$ a.s. when $𝒂^{\prime}\boldsymbol{\Sigma}𝒂 = 0$), so the Cramér-Wold device (`Theorem 8.4`) gives finite-dimensional convergence to $\mathrm{N} _ {m}(𝟎, \boldsymbol{\Sigma})$. In the second part, for general $F$ (possibly with atoms) the corrected strict-upper-indicator brackets in `Example (18.4 EDF bracketing and covering numbers)` satisfy $0 \le \ell _ {j} \le u _ {j} \le 1$ (hence $\ell _ {j}, u _ {j} \in L _ {2}(F){}$) and $N _ {[]}(\epsilon, L _ {2}(F)) \le \lceil \epsilon^{-2} \rceil \le 2\epsilon^{-2}$ for $\epsilon \in (0, 1]$, giving $J _ {[]}(1, L _ {2}) \lt \infty$; Theorem 18.4 then yields asymptotic equicontinuity with respect to the intrinsic semimetric $d _ {2}(\theta _ {1}, \theta _ {2}) = \vert F(\theta _ {1}) - F(\theta _ {2})\vert^{1/2}$, under which $(ℝ, d _ {2})$ is totally bounded since $F(ℝ) \subset [0, 1]$, and the totally-bounded-semimetric form of Theorem 18.3 yields $\nu _ {n} \rightsquigarrow \nu$ in $(\ell^{\infty}(ℝ), \rho)$.

**Note.** The two-part derivation immediately preceding the theorem verifies Conditions 1 and 2 of Theorem 18.3 using the multivariate CLT, the EDF bracketing bound from Section 18.4, and Theorem 18.4. Section 18.8 Donsker's Theorem. Source passage: Ch_18/Ch_18.md, lines 381-385; proof lines 341-379; manuscript p. 368.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch18/DonskerAndKS.lean#L233-L335). Also: [`theorem_18_8_weakConvergesOuter_congr_ae`](../../../lean/Hansen_PSE/Ch18/DonskerAndKS.lean#L337-L349), [`theorem_18_8_of_aemeasurable`](../../../lean/Hansen_PSE/Ch18/DonskerAndKS.lean#L351-L382)

---

### Definition (18.8 Brownian bridge)

**Depends on:** Definition (18.6 stochastic process)

**Statement.**
An important special case occurs when $F(\theta)$ is the uniform distribution $U[0,1]$. Then the limit stochastic process has the distribution $B(\theta) \sim \mathrm{N}(0, \theta(1-\theta))$ with covariance function

$$
    𝔼\left[B\left(\theta _ {1}\right) B\left(\theta _ {2}\right)\right]=\theta _ {1} \wedge \theta _ {2}-\theta _ {1} \theta _ {2} .
$$

This stochastic process is known as a **Brownian bridge**.

**Note (addendum).** Mathematical completion: To define a standard Brownian bridge uniquely as a tight Borel random element of $(\ell^{\infty}([0, 1]), \rho)$, one requires $(B(\theta)) _ {\theta \in [0, 1]}$ to be a **jointly Gaussian** mean-zero process (all finite-dimensional marginals $(B(\theta _ {1}), \dots, B(\theta _ {m}))$ jointly multivariate normal with covariance $\theta _ {j} \wedge \theta _ {k} - \theta _ {j}\theta _ {k}$) possessing **almost surely continuous sample paths** $B \in C[0, 1]$ (with $B(0) = B(1) = 0$ a.s.). Explicitly, if $(W(\theta)) _ {\theta \in [0, 1]}$ is standard Brownian motion (`hansen_2022_econometrics :: Definition 16.1`), $B(\theta) := W(\theta) - \theta W(1)$ (`hansen_2022_econometrics :: Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge)`) is jointly Gaussian, continuous on $[0, 1]$, satisfies $𝔼[B(\theta _ {1})B(\theta _ {2})] = \theta _ {1} \wedge \theta _ {2} - \theta _ {1}\theta _ {2}$, and has Gaussian increment variance $\mathop{\mathrm{var}}\nolimits(B(\theta _ {1}) - B(\theta _ {2})) = \vert\theta _ {1} - \theta _ {2}\vert(1 - \vert\theta _ {1} - \theta _ {2}\vert) \le \vert\theta _ {1} - \theta _ {2}\vert$ (so $𝔼[(B(\theta _ {1}) - B(\theta _ {2}))^{4}] \le 3\vert\theta _ {1} - \theta _ {2}\vert^{2}$ also verifies Kolmogorov's continuity criterion directly).

**Note.** Section 18.8 Donsker's Theorem. Source passage: Ch_18/Ch_18.md, lines 395-401; manuscript p. 368.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 18.9

**Depends on:** Definition (18.6 normalized empirical distribution function), Definition (18.6 Kolmogorov-Smirnov statistic), Definition 18.6, Theorem 18.8, Definition (18.8 Brownian bridge)

**Regime.** i.i.d. observations X_i ~ U[0, 1] (and, as noted after the theorem, any continuous null distribution F for the KS_n limit)

**Delivers.** convergence in distribution of nu_n to a standard Brownian bridge B on [0, 1] and of the Kolmogorov-Smirnov statistic KS_n to sup\_{0 <= theta <= 1} &#124;B(theta)&#124;

**Statement.**
**Theorem 18.9** When $X \sim U[0,1]$ then $\nu _ {n} \xrightarrow[d]{ } B$, a standard Brownian bridge on [0,1], and the null asymptotic distribution of the Kolmogorov-Smirnov statistic is

$$
    K S _ {n} \underset{d}{\longrightarrow} \sup _ {0 \leq \theta \leq 1}\vert B(\theta)\vert .
$$

**Referenced equations:**

$$
    \nu _ {n}(\theta)=\sqrt{n}\left(F _ {n}(\theta)-F(\theta)\right) . \qquad (18.5)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 18.9 and $\text{continuous-}F$ extension): Assume $X _ {1}, \dots, X _ {n} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Uniform}[0, 1]$ and $\mathrm{KS} _ {n} := \sup _ {\theta \in ℝ}\vert\nu _ {n}(\theta)\vert$. (1) *Proof for* $X _ {i} \sim \mathrm{Uniform}[0, 1]$: Since $ℙ(0 \le X _ {i} \le 1 \text{ for all } 1 \le i \le n) = 1$, $\nu _ {n}(\theta) = 0$ almost surely for ${\theta \lt 0}$ and ${\theta \ge 1}$, so $\mathrm{KS} _ {n} = \sup _ {0 \le \theta \le 1}\vert\nu _ {n}(\theta)\vert$ a.s. Restricting Theorem 18.8 from $\ell^{\infty}(ℝ)$ to $\ell^{\infty}([0, 1])$ (a ${1}$-Lipschitz map) gives $\nu _ {n} \rightsquigarrow B$ in $(\ell^{\infty}([0, 1]), \rho)$ in the Hoffmann-Jørgensen sense, where $B \in C[0, 1]$ is a tight Borel standard Brownian bridge (`Definition (18.8 Brownian bridge)` and `hansen_2022_econometrics :: Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge)`). The supremum-norm map $g : \ell^{\infty}([0, 1]) \to ℝ$, $g(h) := \sup _ {0 \le \theta \le 1}\vert h(\theta)\vert$, satisfies $\vert g(h _ {1}) - g(h _ {2})\vert \le \sup _ {0 \le \theta \le 1}\vert h _ {1}(\theta) - h _ {2}(\theta)\vert = \rho(h _ {1}, h _ {2})$ by the reverse triangle inequality and is therefore globally ${1}$-Lipschitz ($\rho$-continuous); since $\mathrm{KS} _ {n} = g(\nu _ {n}) = \sup _ {q \in ℚ \cap [0, 1]}\vert\nu _ {n}(q)\vert$ is $(\Omega, ℱ)$-measurable, the Functional Continuous Mapping Theorem in van der Vaart and Wellner (2023, Theorem 1.3.6) (compare `hansen_2022_econometrics :: Theorem 16.5`) yields $\mathrm{KS} _ {n} \xrightarrow{d} \sup _ {0 \le \theta \le 1}\vert B(\theta)\vert$, whose exact Kolmogorov (1933) CDF for $z \gt 0$ is $ℙ(\sup _ {0 \le \theta \le 1}\vert B(\theta)\vert \le z) = 1 - 2\sum _ {k=1}^{\infty}(-1)^{k-1}e^{-2k^{2}z^{2}}$ (Billingsley (1999, eq. (9.40))). (2) *Change-of-variables extension to arbitrary continuous* $F$ *(and conservative bound for discontinuous* $F$): For any CDF $F$ on $ℝ$ with quantile function $q(u) = \inf\lbrace x \in ℝ : F(x) \ge u\rbrace$ (Definition 11.2), let $U _ {1}, \dots, U _ {n} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Uniform}(0, 1)$ with empirical process $\nu _ {n}^{\mathrm{unif}}(u) = \sqrt{n}(G _ {n}(u) - u)$ and set $\tilde{X} _ {i} := q(U _ {i})$. Because the Galois equivalence $\lbrace q(U _ {i}) \le \theta\rbrace = \lbrace U _ {i} \le F(\theta)\rbrace$ holds identically for all $\theta \in ℝ$ and $U _ {i} \in (0, 1)$, $(\tilde{X} _ {1}, \dots, \tilde{X} _ {n}) \stackrel{d}{=} (X _ {1}, \dots, X _ {n})$ and $\sqrt{n}(\tilde{F} _ {n}(\theta) - F(\theta)) = \nu _ {n}^{\mathrm{unif}}(F(\theta))$ pointwise, yielding the exact finite-sample representation $\mathrm{KS} _ {n} \stackrel{d}{=} \sup _ {u \in F(ℝ)}\vert\nu _ {n}^{\mathrm{unif}}(u)\vert$. When $F$ is continuous on $ℝ$, the Intermediate Value Theorem gives $(0, 1) \subset F(ℝ)$, so right-continuity of $\nu _ {n}^{\mathrm{unif}}$ on $[0, 1)$ and $\nu _ {n}^{\mathrm{unif}}(0) = \nu _ {n}^{\mathrm{unif}}(1) = 0$ a.s. make $\mathrm{KS} _ {n} \stackrel{d}{=} \sup _ {0 \le u \le 1}\vert\nu _ {n}^{\mathrm{unif}}(u)\vert$ **exactly distribution-free in every finite sample $n \ge 1$**, with limit $\sup _ {0 \le \theta \le 1}\vert B(\theta)\vert$; when $F$ has jump discontinuities, $h \mapsto \sup _ {u \in F(ℝ)}\vert h(u)\vert$ remains ${1}$-Lipschitz on $\ell^{\infty}([0, 1])$, giving $\mathrm{KS} _ {n} \xrightarrow{d} \sup _ {u \in \overline{F(ℝ)}}\vert B(u)\vert$, which is stochastically dominated by $\sup _ {0 \le \theta \le 1}\vert B(\theta)\vert$ (making uniform Kolmogorov-Smirnov critical values conservative).

**Note.** The sentence preceding the theorem introduces the KS_n limit as a corollary of Theorem 18.8 in the U[0, 1] case (by continuous mapping with respect to the uniform metric (18.6)), and the paragraph following the theorem notes that a change-of-variables argument extends the same null asymptotic distribution of KS_n to any continuous distribution function F(theta). Section 18.8 Donsker's Theorem. Source passage: Ch_18/Ch_18.md, lines 404-408; manuscript p. 368.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Kolmogoroff, Andrei N. (1933): *Grundbegriffe der Wahrscheinlichkeitsrechnung*, Springer. · [DOI 10.1007/978-3-642-49888-6](https://doi.org/10.1007/978-3-642-49888-6) (4) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch18/DonskerAndKS.lean#L995-L1030). Also: [`theorem_18_9_of_aemeasurable`](../../../lean/Hansen_PSE/Ch18/DonskerAndKS.lean#L1032-L1074), [`theorem_18_9_continuous_ks_of_aemeasurable`](../../../lean/Hansen_PSE/Ch18/DonskerAndKS.lean#L1076-L1108), [`theorem_18_9`](../../../lean/Hansen_PSE/Ch18/DonskerAndKS.lean#L867-L993)

---

[Previous part](part_02.md) · End of [`ch18`](../ch18.md)
