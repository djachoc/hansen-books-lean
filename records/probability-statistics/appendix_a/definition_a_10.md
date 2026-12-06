[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition A.10

**Depends on:** Definition A.5, Definition A.6, Definition A.8

**Statement.**
**Definition A.10** The **exponential function** is $e^{x}=\exp (x)=\sum _ {i=0}^{\infty} \frac{x^{i}}{i!}$

**Note (addendum).** Mathematical completion: Well-posedness of $\exp(x) = \sum _ {i=0}^{\infty} x^{i}/i!$ for every $x \in ℝ$ (and $x \in ℂ$; `NormedSpace.exp` / `Real.exp` in `Mathlib`, Rudin (1976, Equation 8.1)) requires the power-series convention $x^{0} := 1$ at $x = 0$ (so $\exp(0) = 1/0! = 1$) together with global absolute convergence: for $x \ne 0$, setting $c _ {i} := \vert x\vert^{i}/i! \gt 0$ gives $\lim _ {i \to \infty} (c _ {i+1}/c _ {i}) = \lim _ {i \to \infty} \vert x\vert/(i + 1) = 0 \lt 1$, so $\sum _ {i=0}^{\infty} x^{i}/i!$ converges absolutely by item 2 of `Theorem A.3` (and converges uniformly on every compact interval $[-R, R]$ since $\vert x\vert^{i}/i! \le R^{i}/i!$ with $\sum _ {i=0}^{\infty} R^{i}/i! \lt \infty$). Also note that $e^{x}$ is introduced here as synonymous notation for $\exp(x)$; once $e := \exp(1)$ and $\log(e) = 1$ are proved in `Theorem A.7` and `Theorem A.8`, this agrees with general real exponentiation $a^{x} := \exp(x \log a)$ (`Real.rpow_def_of_pos`) at $a = e$.

**Note.** The opening paragraph of the section introduces general exponentials $a^{x}$ and notes $e \simeq 2.718\ldots$. Section A.4 Exponential. Source passage: Appendix_A/Appendix_A.md, lines 98-98; manuscript p. 374.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
