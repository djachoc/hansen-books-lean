[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.23 multivariate AIMSE)

**Depends on:** Definition (19.8 AMSE and AIMSE), Definition (19.22 multivariate product kernel and regression estimators)

**Statement.**
When $X$ is vector-valued we define the AIMSE as the integral of the squared bias plus variance, integrating with respect to $f(x) w(x)$ where $w(x)$ is an integrable weight function. For notational simplicity consider the case that there is a single common bandwidth $h$. In this case the AIMSE of $\widehat{m}(x)$ equals

$$
    \mathop{\mathrm{AIMSE}}\nolimits=h^{4} \int _ {S}\left(\sum _ {j=1}^{d} B _ {j}(x)\right)^{2} f(x) w(x) d x+\frac{R _ {K}^{d}}{n h^{d}} \int _ {S} \sigma^{2}(x) w(x) d x .
$$

We see that the squared bias is of order $h^{4}$, the same as in the single regressor case. The variance, however, is of larger order $\left(n h^{d}\right)^{-1}$.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$, $h \gt 0$, and Borel-measurable $w : S \to [0, \infty)$ such that $\bar{B} _ {d} := \int _ {S}\bigl(\sum _ {j=1}^{d} B _ {j}(x)\bigr)^{2}f(x)w(x)\thinspace dx \lt \infty$ and $\bar{\sigma}^{2} := \int _ {S}\sigma^{2}(x)w(x)\thinspace dx \lt \infty$. Notice that for multivariate local linear regression with isotropic bandwidth $h _ {1} = \dots = h _ {d} = h$, $\sum _ {j=1}^{d} B _ {j,\mathrm{LL}}(x) = \frac{1}{2}\sum _ {j=1}^{d}\frac{\partial^{2}m(x)}{\partial x _ {j}^{2}} = \frac{1}{2}\Delta m(x)$ is half the Laplacian of $m$; thus for $d \ge 2$, $\bar{B} _ {d}$ can vanish even for genuinely nonlinear **harmonic** functions (such as $m(x _ {1}, x _ {2}) = x _ {1}^{2} - x _ {2}^{2}$ on $ℝ^{2}$, where $\frac{\partial^{2}m}{\partial x _ {1}^{2}} + \frac{\partial^{2}m}{\partial x _ {2}^{2}} = 2 - 2 = 0$ cancels the $O(h^{2})$ leading bias under equal bandwidths, though not under distinct coordinate bandwidths $h _ {1} \ne h _ {2}$ where $\mathop{\mathrm{AIMSE}}\nolimits(h _ {1}, \dots, h _ {d}) = \int _ {S}(\sum _ {j=1}^{d} h _ {j}^{2}B _ {j}(x))^{2}f(x)w(x)\thinspace dx + \frac{R _ {K}^{d}\bar{\sigma}^{2}}{n h _ {1}\cdots h _ {d}}$).

**Note.** Section 19.23 Curse of Dimensionality. Source passage: Ch_19/Ch_19.md, lines 883-889; manuscript p. 697-698.
