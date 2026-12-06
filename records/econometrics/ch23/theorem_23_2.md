[Econometrics: records](../README.md) / [`ch23`](README.md)

### Theorem 23.2

**Depends on:** Definition (23.3 nonlinear least squares estimator), Assumption 23.1, Theorem 23.1, Definition (23.4 linearized regressor and asymptotic variance matrices), Assumption 23.2, Theorem 22.4, Result (Cauchy-Schwarz Inequality B.32)

**Regime.** i.i.d. sample; correctly specified twice-differentiable nonlinear regression with fourth-moment bounds, positive definite $𝑸$, and interior identified parameter $\theta _ {0}$; inherited: Assumption 23.1, Assumption 23.2.

**Delivers.** Asymptotic normality $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, 𝑽)$ with sandwich covariance matrix $𝑽 = 𝑸^{-1}\Omega 𝑸^{-1}$.

**Statement.**
**Theorem 23.2 Asymptotic Normality of NLLS Estimator**
If Assumptions 23.1 and 23.2 hold then $\sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right) \xrightarrow[d]{ } \mathrm{N}(0, 𝑽)$ as $n \rightarrow \infty$, where $𝑽=𝑸^{-1} \Omega 𝑸^{-1}$.

**Referenced equations:**

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\Vert Y\Vert^{2}\right)^{1 / 2} . \qquad (\text{B.32})
$$

**Proof.**
We appeal to Theorem 22.4 which holds under five conditions (in addition to consistency, which was established in Theorem 23.1). It is convenient to rescale the criterion so that $\rho _ {i}(\theta)=\frac{1}{2}\left(Y _ {i}-m\left(X _ {i}, \theta\right)\right)^{2}$. Then $\psi _ {i}=-m _ {\theta i} e _ {i}$.

To show condition 1, by the Cauchy-Schwarz inequality (B.32) and Assumption 23.2.2 and 23.2.4

$$
    𝔼\left\Vert\psi _ {i}\right\Vert^{2}=𝔼\left\Vert m _ {\theta i} e _ {i}\right\Vert^{2} \leq\left(𝔼\left\Vert m _ {\theta i}\right\Vert^{4} 𝔼\left[e _ {i}^{4}\right]\right)^{1 / 2}\lt\infty .
$$

We next show condition 3. Using Assumption 23.2.1, we calculate that

$$
    S(\theta)=𝔼\left[\rho _ {i}(\theta)\right]=\frac{1}{2} 𝔼\left[e^{2}\right]+\frac{1}{2} 𝔼\left[\left(m\left(X, \theta _ {0}\right)-m(X, \theta)\right)^{2}\right] .
$$

Thus

$$
    \psi(\theta)=\frac{\partial}{\partial \theta} S(\theta)=-𝔼\left[m _ {\theta}(X, \theta)\left(m\left(X, \theta _ {0}\right)-m(X, \theta)\right)\right]
$$

with derivative

$$
    \begin{aligned}
    𝑸(\theta) & =-\frac{\partial}{\partial \theta^{\prime}} 𝔼\left[m _ {\theta}(X, \theta)\left(m\left(X, \theta _ {0}\right)-m(X, \theta)\right)\right] \cr
    & =𝔼\left[m _ {\theta}(X, \theta) m _ {\theta}(X, \theta)^{\prime}\right]-𝔼\left[m _ {\theta \theta}\left(X, \theta _ {0}\right)\left(m\left(X, \theta _ {0}\right)-m(X, \theta)\right)\right] . \qquad (23.10)
    \end{aligned}
$$

This exists and is continuous for $\theta \in 𝒩$ under Assumption 23.2.4.

Evaluating (23.10) at $\theta _ {0}$ we obtain

$$
    𝑸=𝑸\left(\theta _ {0}\right)=𝔼\left[m _ {\theta i} m _ {\theta i}^{\prime}\right]\gt0
$$

under Assumption 23.2.5. This verifies condition 2.

Condition 4 holds if $\psi(Y, X, \theta)=m _ {\theta}(X, \theta)(Y-m(X, \theta))$ is Lipschitz-continuous in $\theta \in 𝒩$. This holds because both $m _ {\theta}(X, \theta)$ and $m(X, \theta)$ are differentiable in the compact set $\theta \in 𝒩$, and bounded fourth moments (Assumptions 23.2.2 and 23.2.4) implies that the Lipschitz bound for $\psi(Y, X, \theta)$ has a finite second moment.

Condition 5 is implied by Assumption 23.2.6.

Together, the five conditions of Theorem 22.4 are satisfied and the stated result follows.

**Note (printed slip).** In the proof, equation (23.10) prints $m _ {\theta \theta}(X, \theta _ {0})$ in the second expectation on the right-hand side; differentiating $m _ {\theta}(X, \theta)$ with respect to $\theta^{\prime}$ yields $m _ {\theta \theta}(X, \theta)$.

**Note (addendum).** Mathematical completion (complete derivation via `Theorem 22.4`, misspecification Hessian, and homoskedastic case): Under `Assumption 23.1` and the local supremum-envelope form of `Assumption 23.2` on $\overline{B}(\theta _ {0}, r _ {0}) \subset 𝒩 \cap \mathop{\mathrm{int}}\nolimits(\Theta)$ ($m(X, \cdot) \in C^{2}(\overline{B}(\theta _ {0}, r _ {0}))$ a.s. and $M _ {0}, M _ {1}, M _ {2} \in L^{4}(P){}$), set $\rho(Y, X, \theta) := \frac{1}{2}(Y - m(X, \theta))^{2}$, so $\psi(Y, X, \theta) = \nabla _ {\theta}\rho(Y, X, \theta) = -m _ {\theta}(X, \theta)(Y - m(X, \theta))$ (note that the Condition 4 sentence of the book's proof, manuscript p. 787, omits the leading minus sign in $\psi(Y, X, \theta)$, which does not affect the Lipschitz modulus) and $\nabla _ {\theta}^{2}\rho(Y, X, \theta) = m _ {\theta}(X, \theta)m _ {\theta}(X, \theta)^{\prime} - m _ {\theta\theta}(X, \theta)(Y - m(X, \theta))$. (1) *Score moments*: By (B.7) of `Result (Loève's cr Inequality B.5)` with $r = 4$, $𝔼[e _ {i}^{4}] \le 8𝔼[Y _ {i}^{4}] + 8𝔼\vert m(X _ {i}, \theta _ {0})\vert^{4} \lt \infty$, so `Result (Cauchy-Schwarz Inequality B.32)` gives $𝔼\Vert\psi _ {i}\Vert^{2} \le (𝔼\Vert m _ {\theta i}\Vert^{4}𝔼[e _ {i}^{4}])^{1/2} \lt \infty$, while `Assumption 23.2` Part 1 ($𝔼[e _ {i} \mid X _ {i}] = 0$) and `Theorem 2.2`–`Theorem 2.3` give $𝔼[\psi _ {i}] = -𝔼[m _ {\theta i}𝔼[e _ {i} \mid X _ {i}]] = 0$ and $\mathop{\mathrm{var}}\nolimits[\psi _ {i}] = \Omega$. (2) *Dominated differentiation and Hessian*: On $\overline{B}(\theta _ {0}, r _ {0})$, $\Vert\psi(Y, X, \theta)\Vert \le M _ {1}(X)(\vert Y\vert + M _ {0}(X)) \in L^{2} \subset L^{1}$ and $\Vert\nabla _ {\theta}^{2}\rho(Y, X, \theta)\Vert \le M _ {1}(X)^{2} + M _ {2}(X)(\vert Y\vert + M _ {0}(X)) \in L^{2} \subset L^{1}$. By Newey and McFadden (1994, Lemma 3.6), differentiation commutes twice with $𝔼[\cdot]$ on $B(\theta _ {0}, r _ {0})$ and $𝑸(\theta) = 𝔼[m _ {\theta}(X, \theta)m _ {\theta}(X, \theta)^{\prime}] - 𝔼[m _ {\theta\theta}(X, \theta)(Y - m(X, \theta))]$ is continuous by DCT. Under `Assumption 23.2` Part 1 ($Y = m(X, \theta _ {0}) + e$ with $𝔼[e \mid X] = 0$), $𝔼[m _ {\theta\theta}(X, \theta)e] = 𝔼[m _ {\theta\theta}(X, \theta)𝔼[e \mid X]] = 0$, yielding the corrected (23.10) with $m _ {\theta\theta}(X, \theta)$ and $𝑸(\theta _ {0}) = 𝔼[m _ {\theta i}m _ {\theta i}^{\prime}] = 𝑸 \gt 0$ because $-𝔼[m _ {\theta\theta}(X, \theta _ {0})e] = 0$ vanishes; by contrast, under *misspecification* ($m(X, \theta _ {0}) \ne 𝔼[Y \mid X]$, dropping `Assumption 23.2` Part 1), this second-derivative correction survives as $𝑸 _ {\text{mis}} = 𝔼[m _ {\theta i}m _ {\theta i}^{\prime} - m _ {\theta\theta}(X _ {i}, \theta _ {0})e _ {i}]$ (White (1982b); Newey and McFadden (1994, Section 4.2)), giving $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, 𝑸 _ {\text{mis}}^{-1}\Omega 𝑸 _ {\text{mis}}^{-1})$ when $𝑸 _ {\text{mis}} \gt 0$. (3) *Lipschitz score condition*: By the Mean Value Theorem on convex $\overline{B}(\theta _ {0}, r _ {0})$, $\Vert\psi(Y, X, \theta _ {1}) - \psi(Y, X, \theta _ {2})\Vert \le B(Y, X)\Vert\theta _ {1} - \theta _ {2}\Vert$ with $B(Y, X) := M _ {1}(X)^{2} + M _ {2}(X)(\vert Y\vert + M _ {0}(X))$ satisfying $𝔼[B(Y, X)^{2}] \le 2𝔼[M _ {1}(X)^{4}] + 2(𝔼[M _ {2}(X)^{4}])^{1/2}(8𝔼[Y^{4}] + 8𝔼[M _ {0}(X)^{4}])^{1/2} \lt \infty$. Thus `Theorem 23.1` and `Theorem 22.4` yield $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, 𝑸^{-1}\Omega 𝑸^{-1})$ (with influence function $𝑸^{-1}m _ {\theta i}e _ {i}$, Jennrich (1969, Theorem 7)); under conditional homoskedasticity $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}$ a.s., $\Omega = 𝔼[m _ {\theta i}m _ {\theta i}^{\prime}𝔼[e _ {i}^{2} \mid X _ {i}]] = \sigma^{2}𝑸$ reduces $𝑽$ to $\sigma^{2}𝑸^{-1}$.

**Note.** Under conditional homoskedasticity $𝔼[e^{2} \mid X] = \sigma^{2}$, $\Omega = \sigma^{2}𝑸$ and the asymptotic covariance matrix simplifies to $𝑽 = \sigma^{2}𝑸^{-1}$. Section 23.4 Asymptotic Distribution. Source passage: Ch_23/Ch_23.md, lines 184-185; proof lines 481-524; manuscript p. 778.

**Note (references).** (1) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch23/NLLSNormality.lean#L13-L132)
