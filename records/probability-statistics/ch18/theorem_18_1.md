[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Theorem 18.1

**Depends on:** Definition (18.3 empirical distribution function), Definition 18.1, Definition 18.2, Definition 18.4, Definition 18.5, Theorem 18.2, Example (18.4 envelope functions), Example (18.4 EDF bracketing and covering numbers)

**Regime.** i.i.d. scalar observations with arbitrary distribution function F; no regularity or continuity condition on F

**Delivers.** uniform convergence in probability of the empirical distribution function F_n to F over R

**Statement.**
**Theorem 18.1 Glivenko-Cantelli**. If $X _ {i} \in ℝ$ are i.i.d. with distribution $F(\theta)$, then

$$
    \sup _ {\theta \in ℝ}\left\vert F _ {n}(\theta)-F(\theta)\right\vert \xrightarrow[p]{ } 0 \text {. } \qquad (18.4)
$$

**Referenced equations:**

$$
    F _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} \mathbb{1}\left\lbrace X _ {i} \leq \theta\right\rbrace . \qquad (18.3)
$$

**Proof.**
After Theorem 18.1 we stated that its proof follows from Theorem 18.2. As we showed in the previous section, for the EDF the envelope function is $G(X)=1$ which is bounded, and the bracketing numbers satisfy $N _ {[]}\left(\epsilon, L _ {1}\right) \leq 2 \epsilon^{-1}\lt\infty$. This satisfies the conditions for Theorem 18.2. Thus $F _ {n}(\theta)$ satisfies the ULLN. This completes the proof of Theorem 18.1.

**Note (addendum).** Mathematical completion: (1) *Measurability*: Because both $F _ {n}$ and $F$ are right-continuous on $ℝ$ and $ℚ$ is dense in $ℝ$ from the right, $\sup _ {\theta \in ℝ}\vert F _ {n}(\theta) - F(\theta)\vert = \sup _ {q \in ℚ}\vert F _ {n}(q) - F(q)\vert$, which is a countable supremum of measurable random variables and hence $(\Omega, ℱ)$-measurable on any probability space. (2) *Self-contained proof for arbitrary* $F$ *(continuous, discrete, or mixed)*: The deferred proof in Section 18.5 invokes the EDF bracketing bound from `Example (18.4 EDF bracketing and covering numbers)`, which requires strict upper indicators when $F$ has jump discontinuities. Directly, fix $\epsilon \in (0, 1)$, set $M = \lceil 1/\epsilon \rceil \ge 2$, and define $\theta _ {j} = \inf\lbrace\theta \in ℝ : F(\theta) \ge j/M\rbrace \in ℝ$ for $j = 1, \dots, M - 1$, with $\theta _ {0} = -\infty$ and $\theta _ {M} = +\infty$. By right-continuity and monotonicity of $F$, $F(\theta _ {j}-) \le j/M \le F(\theta _ {j})$ where $F(\theta-) := \lim _ {t \uparrow \theta}F(t) = ℙ(X _ {1} \lt \theta)$, so $F(\theta _ {j}-) - F(\theta _ {j-1}) \le 1/M \le \epsilon$ for all $j = 1, \dots, M$ (with $F(-\infty) = 0$ and $F(+\infty-) = 1$). On every nonempty open interval $(\theta _ {j-1}, \theta _ {j})$, monotonicity of $F _ {n}$ and $F$ gives $F _ {n}(\theta _ {j-1}) - F(\theta _ {j}-) \le F _ {n}(\theta) - F(\theta) \le F _ {n}(\theta _ {j}-) - F(\theta _ {j-1})$, where $F _ {n}(\theta-) := \frac{1}{n}\sum _ {i=1}^{n}\mathbb{1}\lbrace X _ {i} \lt \theta\rbrace$; combining this with exact evaluation at $\theta _ {1}, \dots, \theta _ {M-1}$ yields the deterministic bound $\sup _ {\theta \in ℝ}\vert F _ {n}(\theta) - F(\theta)\vert \le \max _ {1 \le j \le M-1}\max(\vert F _ {n}(\theta _ {j}) - F(\theta _ {j})\vert, \vert F _ {n}(\theta _ {j}-) - F(\theta _ {j}-)\vert) + \epsilon$. Applying the WLLN (Theorem 7.4) to each of the ${2}(M - 1)$ bounded i.i.d. indicator averages and part 6 of Theorem 1.2 gives $ℙ(\sup _ {\theta \in ℝ}\vert F _ {n}(\theta) - F(\theta)\vert \gt 2\epsilon) \to 0$; replacing the WLLN by the strong law of large numbers as in van der Vaart (1998, Theorem 19.1) (or reverse-submartingale convergence in Kosorok (2008, Lemma 8.16)) strengthens (18.4) to almost-sure uniform convergence $\sup _ {\theta \in ℝ}\vert F _ {n}(\theta) - F(\theta)\vert \to 0$ almost surely. For companion bootstrap applications of Theorem 18.1, see `hansen_2022_econometrics :: Definition (10.9 bootstrap distribution)` and `hansen_2022_econometrics :: Procedure (10.9 empirical distribution simulation)`.

**Note.** Stated in Section 18.3 with its proof deferred until after Theorem 18.2 in Section 18.5, where it is deduced from Theorem 18.2(a) using the EDF envelope and bracketing bound from Section 18.4. Section 18.3 Glivenko-Cantelli Theorem. Source passage: Ch_18/Ch_18.md, lines 58-62; proof lines 186-186; manuscript p. 357.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch18/GlivenkoCantelliAndULLN.lean#L163-L281)
