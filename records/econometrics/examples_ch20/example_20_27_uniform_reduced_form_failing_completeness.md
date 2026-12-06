[Econometrics: records](../README.md) / [`examples_ch20`](README.md)

### Example (20.27 uniform reduced form failing completeness)

**Depends on:** Definition (20.27 NPIV integral equation and ill-posed inverse problem), Proposition 20.1

**Statement.**
As we stated above, completeness may not be satisfied even if the reduced form relationship is strong. This may be easiest to see by a constructed example ${ }^{9}$. Suppose that the reduced form is $X=Z+u$, $\mathop{\mathrm{var}}\nolimits[Z]=1, u$ is independent of $Z$, and $u$ is distributed $U[-1,1]$. This reduced form equation has $R^{2}=$ 0.75 so is strong. The reduced form conditional density is $f(x \mid z)=1 / 2$ on $[-1+z, 1+z]$. Consider $\delta(x)=\sin (x / \pi)$. We calculate that

$$
    \int \delta(x) f(x \mid z) d x=\int _ {-1+z}^{1+z} \sin (x / \pi) d x=0
$$

for every $z$, because $\sin (x / \pi)$ is periodic on intervals of length 2 and integrates to zero over [-1,1]. This means that equation (20.37) holds ${ }^{10}$ for $m(x)+\sin (x / \pi)$. Thus $m(x)$ is not identified. This is despite the fact that the reduced form equation is strong.

**Referenced equations:**

$$
    \mu(z)=\int m(x) f(x \mid z) d x \qquad (20.37)
$$

**Note (addendum).** The example sets $\delta(x) = \sin(x / \pi)$ under $X = Z + u$ with $u \sim U[-1, 1]$ independent of $Z$, drops the density factor ${1}/2$ in writing $\int \delta(x) f(x \mid z) d x = \int _ {-1+z}^{1+z} \sin(x / \pi) d x$, and claims this integral vanishes for every $z$ because $\sin(x / \pi)$ has period ${2}$. In fact $\sin(x / \pi)$ has period $2 \pi^2$ so $\int _ {-1+z}^{1+z} \sin(x / \pi) d x$ is nonzero in general; the intended 2-periodic perturbation is $\delta(x) = \sin(\pi x)$, for which $\frac{1}{2} \int _ {-1+z}^{1+z} \sin(\pi x) d x = 0$ for all $z$.

**Note (addendum).** Mathematical completion: Under $X = Z + u$ with $\mathop{\mathrm{var}}\nolimits(Z) = 1$, $u \sim U[-1, 1]$ ($𝔼[u] = 0$, $\mathop{\mathrm{var}}\nolimits(u) = \frac{1}{12}(1 - (-1))^{2} = \frac{1}{3}$), and $u \perp Z$, we verify $\mathop{\mathrm{var}}\nolimits(X) = 1 + \frac{1}{3} = \frac{4}{3}$ and population first-stage $R^{2} = \frac{\mathop{\mathrm{var}}\nolimits(𝔼[X \mid Z])}{\mathop{\mathrm{var}}\nolimits(X)} = \frac{\mathop{\mathrm{var}}\nolimits(Z)}{\mathop{\mathrm{var}}\nolimits(X)} = \frac{1}{4/3} = 0.75$. Beyond a single sinusoidal perturbation, the conditional expectation operator $(T\delta)(z) = \frac{1}{2}\int _ {z-1}^{z+1}\delta(x)\thinspace dx = (\delta \ast \frac{1}{2}\mathbb{1} _ {[-1,1]})(z)$ acts in Fourier space via $\widehat{T\delta}(\omega) = \frac{\sin\omega}{\omega}\widehat{\delta}(\omega)$, whose sinc multiplier vanishes at every nonzero integer multiple $\omega = k\pi$ ($k \in ℤ \setminus \lbrace0\rbrace$); consequently, the entire infinite-dimensional space of bounded zero-mean ${2}$-periodic functions $𝒩 := \bigl\lbrace\sum _ {k=1}^{\infty}(a _ {k}\cos(k\pi x) + b _ {k}\sin(k\pi x)) : \sum _ {k=1}^{\infty}(\vert a _ {k}\vert + \vert b _ {k}\vert) \lt \infty\bigr\rbrace$ satisfies $(T\delta)(z) = 0$ identically for all $z \in ℝ$, so bounded, $L^{2}(P _ {X})$-, and $L^{1}(P _ {X})$-completeness all fail despite $R^{2} = 0.75$.

**Note.** Constructed counterexample (attributed in a footnote to Joachim Freyberger) showing that a strong linear first stage ($R^2 = 0.75$) does not imply completeness or nonparametric identification of $m(x)$. Section 20.27 NPIV Identification. Source passage: Ch_20/Ch_20.md, lines 972-978; manuscript p. 733.
