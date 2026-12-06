[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Result (17.3 rescaling kernels and observations)

**Depends on:** Definition (17.3 kernel density estimator)

**Regime.** Deterministic changes of scale by positive constants with the stated corresponding changes of bandwidth.

**Delivers.** Invariance to joint kernel and bandwidth rescaling and the density transformation law under rescaling of the data.

**Statement.**
Kernel estimators are invariant to rescaling the kernel function and bandwidth. That is, the estimator (17.2) using a kernel $K(u)$ and bandwidth $h$ is equal for any $b\gt0$ to a kernel density estimator using the kernel $K _ {b}(u)=K(u / b) / b$ with bandwith $h / b$.

Kernel density estimators are also invariant to data rescaling. That is, let $Y=c X$ for some $c\gt0$. Then the density of $Y$ is $f _ {Y}(y)=f _ {X}(y / c) / c$. If $\widehat{f} _ {X}(x)$ is the estimator (17.2) using the observations $X _ {i}$ and bandwidth $h$, and $\widehat{f} _ {Y}(y)$ is the estimator using the scaled observations $Y _ {i}$ with bandwidth $c h$, then $\widehat{f} _ {Y}(y)=\widehat{f} _ {X}(y / c) / c$.

**Referenced equations:**

$$
    \widehat{f}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) . \qquad (17.2)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of rescaling invariances): (1) *Joint kernel and bandwidth rescaling*: Fix $h \gt 0$ and $b \gt 0$, and set $K _ b(u) := b^{-1} K(u/b)$ and $h _ b := h/b \gt 0$. If $K$ satisfies `Definition 17.1`, then $0 \le K _ b(u) \le \bar{K}/b \lt \infty$, $K _ b(-u) = K _ b(u)$, and substituting $v = u/b$ ($du = b\thinspace dv$) yields $\int _ {-\infty}^\infty K _ b(u)\thinspace du = \int _ {-\infty}^\infty K(v)\thinspace dv = 1$, $\int _ {-\infty}^\infty \vert u\vert^r K _ b(u)\thinspace du = b^r \int _ {-\infty}^\infty \vert v\vert^r K(v)\thinspace dv \lt \infty$ ($\mu _ 2(K _ b) = b^2\mu _ 2(K){}$), and $R _ {K _ b} = b^{-1}R _ K$, so $K _ b$ also satisfies `Definition 17.1`. Evaluating (17.2) with $(K _ b, h _ b)$ at any $x \in ℝ$ gives $\frac{1}{n h _ b}\sum _ {i=1}^n K _ b\negthinspace\left(\frac{X _ i - x}{h _ b}\right) = \frac{1}{n(h/b)}\sum _ {i=1}^n \frac{1}{b}K\negthinspace\left(\frac{(X _ i - x)/(h/b)}{b}\right) = \frac{1}{nh}\sum _ {i=1}^n K\negthinspace\left(\frac{X _ i - x}{h}\right) = \widehat{f}(x)$ (moreover, the AIMSE-optimal bandwidth scales as $h _ 0(K _ b) = (R _ {K _ b}/(\mu _ 2(K _ b)^2 R(f'')))^{1/5}n^{-1/5} = h _ 0(K)/b$, so the oracle estimator $\widehat{f} _ {K _ b, h _ 0(K _ b)} \equiv \widehat{f} _ {K, h _ 0(K)}$ is completely scale-invariant). (2) *Affine/scale equivariance of observations*: Let $c \gt 0$ and $Y = c X$. By `Theorem 2.4` (or directly $ℙ(Y \le y) = ℙ(X \le y/c) = \int _ {-\infty}^{y/c} f _ X(x)\thinspace dx = \int _ {-\infty}^y c^{-1} f _ X(t/c)\thinspace dt$ via $t = c x$), $f _ Y(y) = c^{-1} f _ X(y/c)$. For scaled observations $Y _ i = c X _ i$ and bandwidth $h _ Y = ch \gt 0$, evaluating (17.2) gives $\widehat{f} _ Y(y) = \frac{1}{n(ch)}\sum _ {i=1}^n K\negthinspace\left(\frac{c X _ i - y}{ch}\right) = \frac{1}{c}\cdot\frac{1}{nh}\sum _ {i=1}^n K\negthinspace\left(\frac{X _ i - y/c}{h}\right) = \frac{1}{c}\widehat{f} _ X\negthinspace\left(\frac{y}{c}\right)$ (and more generally for any affine transformation $Y _ i = a + c X _ i$ with $a \in ℝ$, $c \ne 0$, and symmetric $K$, setting $h _ Y = \vert c\vert h$ yields $f _ Y(y) = \vert c\vert^{-1}f _ X((y - a)/c)$ and $\widehat{f} _ Y(y) = \vert c\vert^{-1}\widehat{f} _ X((y - a)/c){}$).

**Note.** Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 85-85, 90-90; manuscript p. 339-340.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L212-L281)
