[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.9

**Depends on:** Definition 9.1, Theorem 9.8

**Regime.** Weak convergence of a uniformly integrable sequence.

**Delivers.** Convergence of expectations to the expectation of the weak limit.

**Statement.**
**Theorem 9.9** If $Z _ {n} \xrightarrow[d]{ } Z$ and $Z _ {n}$ is uniformly integrable then $𝔼\left[Z _ {n}\right] \rightarrow 𝔼[Z]$.

**Proof.**
Without loss of generality assume $Z _ {n}$ is scalar and $Z _ {n} \geq 0$. Let $a \wedge b=\min (a, b)$. Fix ${\epsilon\gt0}$. By Theorem 9.8 $Z$ is integrable, and by assumption $Z _ {n}$ is uniformly integrable. Thus we can find an $M\lt\infty$ such that for all large $n$,

$$
    𝔼[Z-(Z \wedge M)]=𝔼[(Z-M) \mathbb{1}\lbrace Z\gt M\rbrace] \leq 𝔼[Z \mathbb{1}\lbrace Z\gt M\rbrace] \leq \epsilon
$$

and

$$
    𝔼\left[Z _ {n}-\left(Z _ {n} \wedge M\right)\right]=𝔼\left[\left(Z _ {n}-M\right) \mathbb{1}\left\lbrace Z _ {n}\gt M\right\rbrace\right] \leq 𝔼\left[Z _ {n} \mathbb{1}\left\lbrace Z _ {n}\gt M\right\rbrace\right] \leq \epsilon .
$$

The function $\left(Z _ {n} \wedge M\right)$ is continuous and bounded. Since $Z _ {n} \xrightarrow[d]{ } Z$, boundedness implies $𝔼\left[Z _ {n} \wedge M\right] \rightarrow 𝔼[Z \wedge M]$. Thus for $n$ sufficiently large

$$
    \left\vert 𝔼\left[\left(Z _ {n} \wedge M\right)-(Z \wedge M)\right]\right\vert \leq \epsilon .
$$

Applying the triangle inequality and the above three inequalities we find

$$
    \left\vert 𝔼\left[Z _ {n}-Z\right]\right\vert \leq\left\vert 𝔼\left[Z _ {n}-\left(Z _ {n} \wedge M\right)\right]\right\vert+\left\vert 𝔼\left[\left(Z _ {n} \wedge M\right)-(Z \wedge M)\right]\right\vert+\vert 𝔼[Z-(Z \wedge M)]\vert \leq 3 \epsilon .
$$

Since $\epsilon$ is arbitrary we conclude $\left\vert 𝔼\left[Z _ {n}-Z\right]\right\vert \rightarrow 0$ as required.

**Note (addendum).** Mathematical completion (clamping proof on distinct spaces, distributional converse, and Vitali $L^{1}$ equivalence): Assume $𝔼\vert Z _ {n}\vert \lt \infty$ for all sufficiently large $n$ so $𝔼[Z _ {n}]$ is well-defined (cf. Billingsley (1999, Theorem 3.5) and `hansen_2022_econometrics :: Theorem 6.14`). (1) *Completing the printed proof of* $𝔼[Z _ {n}] \to 𝔼[Z]$: First, Definition 9.1 provides $M _ {0} \gt 0$ and $N _ {0}$ with $𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M _ {0}\rbrace] \le 1$ for $n \ge N _ {0}$, so $𝔼\vert Z _ {n}\vert \le M _ {0} + 1$ ($n \ge N _ {0}$) and Theorem 9.8 gives $𝔼\vert Z\vert \le M _ {0} + 1 \lt \infty$. Second, without assuming $Z _ {n} \ge 0$ (as $z \mapsto z \wedge M$ is unbounded below on $ℝ$), define for $M \gt 0$ the bounded continuous two-sided clamping map $g _ {M}(z) := \max(-M, \min(z, M))$ (applied coordinatewise if $Z _ {n} \in ℝ^{k}$ via Theorem 8.6). Since $\vert z - g _ {M}(z)\vert = (\vert z\vert - M)\mathbb{1}\lbrace\vert z\vert \gt M\rbrace \le \vert z\vert\mathbb{1}\lbrace\vert z\vert \gt M\rbrace$, choosing $M$ large makes $\vert 𝔼[Z _ {n}] - 𝔼[g _ {M}(Z _ {n})]\vert \le \epsilon$ for large $n$ and $\vert 𝔼[Z] - 𝔼[g _ {M}(Z)]\vert \le \epsilon$. Third, directly from Definition 8.1 (or Billingsley (1999, Theorem 2.1)), writing $g _ {M}(y) = -M + \int _ {-M}^{M} \mathbb{1}\lbrace y \gt u\rbrace\thinspace du$ and applying Fubini's theorem (Theorem A.23; the integrand $\mathbb{1}\lbrace y \gt u\rbrace$ is bounded on the finite measure space $\Omega \times [-M, M]$) gives $𝔼[g _ {M}(Z _ {n})] = -M + \int _ {-M}^{M} (1 - F _ {Z _ {n}}(u))\thinspace du \to -M + \int _ {-M}^{M} (1 - F _ {Z}(u))\thinspace du = 𝔼[g _ {M}(Z)]$ by Theorem A.26 since $1 - F _ {Z _ {n}}(u) \to 1 - F _ {Z}(u)$ outside the countable jump set of $F _ {Z}$. Fourth, writing $\vert 𝔼[Z _ {n}] - 𝔼[Z]\vert \le \vert 𝔼[Z _ {n}] - 𝔼[g _ {M}(Z _ {n})]\vert + \vert 𝔼[g _ {M}(Z _ {n})] - 𝔼[g _ {M}(Z)]\vert + \vert 𝔼[g _ {M}(Z)] - 𝔼[Z]\vert \le 3\epsilon$ avoids subtracting $Z _ {n} - Z$ across distinct probability spaces (and applying the same proof to $\vert Z _ {n}\vert \xrightarrow{d} \vert Z\vert$ gives $𝔼\vert Z _ {n}\vert \to 𝔼\vert Z\vert$). (2) *Distributional converse* (Billingsley (1999, Theorem 3.6)): Conversely, if $Z _ {n} \xrightarrow{d} Z$ with $𝔼\vert Z _ {n}\vert \lt \infty$ ($\forall n \ge 1$), $𝔼\vert Z\vert \lt \infty$, and $𝔼\vert Z _ {n}\vert \to 𝔼\vert Z\vert$, then $\lbrace Z _ {n}\rbrace$ is uniformly integrable: for every $M \gt 0$, $𝔼[\vert Z _ {n}\vert \wedge M] \to 𝔼[\vert Z\vert \wedge M]$, so subtracting from $𝔼\vert Z _ {n}\vert \to 𝔼\vert Z\vert$ gives $𝔼[(\vert Z _ {n}\vert - M) _ {+}] \to 𝔼[(\vert Z\vert - M) _ {+}]$; since $\vert z\vert\mathbb{1}\lbrace\vert z\vert \gt 2M\rbrace \le 2(\vert z\vert - M) _ {+}$, $\limsup _ {n \to \infty} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt 2M\rbrace] \le 2𝔼[(\vert Z\vert - M) _ {+}] \le 2𝔼[\vert Z\vert\mathbb{1}\lbrace\vert Z\vert \gt M\rbrace] \to 0$ as $M \to \infty$. (3) *Vitali* $L^{1}$ *Convergence Theorem on a common probability space* (cf. Davidson (1994, Theorem 12.8) for the almost-sure case; `MeasureTheory.tendstoInMeasure_iff_tendsto_Lp_finite` in `Mathlib`): For $Z _ {n}, Z \in L^{1}(\Omega, ℱ, ℙ)$, $𝔼\vert Z _ {n} - Z\vert \to 0$ holds if and only if $Z _ {n} \xrightarrow{p} Z$ and $\lbrace Z _ {n}\rbrace _ {n \ge 1}$ is $\sup _ {n \ge 1}$-uniformly integrable: if $Z _ {n} \xrightarrow{p} Z$ and $\lbrace Z _ {n}\rbrace$ is uniformly integrable, then $\vert Z _ {n} - Z\vert \xrightarrow{d} 0$ (`Result (8.2 convergence to a constant)`) and $\vert Z _ {n} - Z\vert\mathbb{1}\lbrace\vert Z _ {n} - Z\vert \gt M\rbrace \le 2\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M/2\rbrace + 2\vert Z\vert\mathbb{1}\lbrace\vert Z\vert \gt M/2\rbrace$ makes $\lbrace\vert Z _ {n} - Z\vert\rbrace$ uniformly integrable, so (1) gives $𝔼\vert Z _ {n} - Z\vert \to 0$; conversely, if $𝔼\vert Z _ {n} - Z\vert \to 0$, Theorem 7.3 gives $Z _ {n} \xrightarrow{p} Z$ and $𝔼[\vert Z _ {n}\vert\mathbb{1} _ {A}] \le 𝔼\vert Z _ {n} - Z\vert + 𝔼[\vert Z\vert\mathbb{1} _ {A}]$ yields uniform integrability by Davidson (1994, Theorem 12.9).

**Note.** Section 9.7 Convergence of Moments. Source passage: Ch_09/Ch_09.md, lines 235-235; proof lines 593-617; manuscript p. 184.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L1061-L1262). Also: [`theorem_9_9_abs`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L1264-L1283)
