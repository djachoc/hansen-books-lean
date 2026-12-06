[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Definition 16.2

**Depends on:** Definition 16.1, Definition (16.3 posterior density)

**Statement.**
**Definition 16.2** Let $\pi(\theta \mid X)$ be a posterior density. If $C$ is an interval such that

$$
    \int _ {C} \pi(\theta \mid X) d \theta=1-\eta
$$

and for all $\theta _ {1}, \theta _ {2} \in C$

$$
    \pi\left(\theta _ {1} \mid X\right) \geq \pi\left(\theta _ {2} \mid X\right)
$$

then the interval $C$ is called a **highest posterior density (HPD)** interval of probability $1-\alpha$.

**Note (printed slip).** The condition prints “for all $\theta _ 1,\theta _ 2\in C$” (which would force $\pi(\theta\mid X)$ to be constant on $C$); read “for all $\theta _ 1\in C$ and $\theta _ 2\notin C$”.

**Note (printed slip).** The last sentence gives probability $1-\alpha$ where the defining integral gives $1-\eta$.

**Note (addendum).** Mathematical completion: An HPD set that is a single connected interval need not exist when $\pi(\cdot \mid X)$ is multimodal: for example, if $\theta \mid X \sim \frac{1}{2}\mathrm{N}(-3, 1) + \frac{1}{2}\mathrm{N}(3, 1)$ and $1 - \eta = 0.5$, every upper level set $\lbrace\theta \in ℝ : \pi(\theta \mid X) \ge k\rbrace$ of posterior mass ${0.5}$ is a disjoint union of two intervals around $-3$ and ${3}$, so in general (and for vector $\theta \in ℝ^{k}$) one defines a $1 - \eta$ HPD region as a Borel superlevel set $C(k) = \lbrace\theta \in \Theta : \pi(\theta \mid X) \ge k\rbrace$ satisfying $\int _ {C(k)} \pi(\theta \mid X)\thinspace d\theta = 1 - \eta$. For $\eta \in (0, 1)$, a unique closed $1 - \eta$ HPD interval is guaranteed to exist when $\pi(\cdot \mid X)$ is continuous and unimodal on $ℝ$ (so every superlevel set is a closed bounded interval) and has no flat plateaus of positive Lebesgue measure ($\lambda(\lbrace\theta : \pi(\theta \mid X) = k\rbrace) = 0$ for all $k \gt 0$), since $k \mapsto \int _ {\lbrace\pi \ge k\rbrace} \pi(\theta \mid X)\thinspace d\theta$ is then continuous (by `Theorem A.26`) and strictly decreasing from ${1}$ ($k \downarrow 0$) to ${0}$ ($k \uparrow \max \pi$). Unlike equal-tailed quantile credible intervals (`Result (11.13 quantile equivariance)`), HPD intervals are *not* equivariant under nonlinear smooth strictly monotone reparameterizations $\psi = h(\theta)$, because the Jacobian factor $\vert(h^{-1})^{\prime}(\psi)\vert$ in $\pi _ {\psi}(\psi \mid X) = \pi _ {\theta}(h^{-1}(\psi) \mid X)\vert(h^{-1})^{\prime}(\psi)\vert$ (`Theorem 2.4`) distorts density level sets (`Example (16.10 Normal Variance)`).

**Note.** Section 16.10 Credible Sets. Source passage: Ch_16/Ch_16.md, lines 487-499; manuscript p. 328.
