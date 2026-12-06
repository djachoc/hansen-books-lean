[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.12 cross-validation criterion)

**Depends on:** Definition (19.11 nonparametric residuals and leave-one-out prediction errors), Definition (19.12 integrated mean-squared error)

**Statement.**
The difference $\widehat{m}(x, h)-m(x)$ at $x=X _ {i}$ can be estimated by the leave-one-out prediction errors (19.10)

$$
    \widetilde{e} _ {i}(h)=Y _ {i}-\widetilde{m} _ {-i}\left(X _ {i}, h\right)
$$

where we are being explicit about the dependence on the bandwidth $h$. A reasonable estimator of $\mathop{\mathrm{IMSE}}\nolimits _ {n}(h)$ is the weighted average mean squared prediction errors

$$
    \mathop{\mathrm{CV}}\nolimits(h)=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}(h)^{2} w\left(X _ {i}\right) . \qquad (19.11)
$$

This function of $h$ is known as the **cross-validation criterion**. Once again, if $X$ has bounded support then the weights $w\left(X _ {i}\right)$ can be omitted and this is typically done in practice.

**Referenced equations:**

$$
    \widetilde{e} _ {i}=Y _ {i}-\widetilde{Y} _ {i} . \qquad (19.10)
$$

**Note (addendum).** Mathematical completion: By the rank-one leverage shortcut from `Definition (19.11 nonparametric residuals and leave-one-out prediction errors)`, whenever every observation satisfies $w _ {ii}(h) \lt 1$ (and $𝑴 _ {i}(h) \gt 0$), (19.11) admits the single-pass closed form $\mathrm{CV}(h) = \frac{1}{n}\sum _ {i=1}^{n}\frac{(Y _ {i} - \widehat{m}(X _ {i}, h))^{2}}{(1 - w _ {ii}(h))^{2}}w(X _ {i})$. For compactly supported kernels on $[-a, a]$ (such as Epanechnikov or Rectangular), if $h \le a^{-1}\min _ {j \ne i}\vert X _ {j} - X _ {i}\vert$ for some $i$ with $w(X _ {i}) \gt 0$, then $\sum _ {j \ne i} K((X _ {j} - X _ {i})/h) = 0$ ($w _ {i i}(h) = 1$) leaves $\widetilde{m} _ {-i}(X _ {i}, h)$ undefined unless $h$ is restricted above the isolation threshold $h _ {\ell} \gt a^{-1}\max _ {i : w(X _ {i}) \gt 0}\min _ {j \ne i}\vert X _ {j} - X _ {i}\vert$ (or a trimming weight $w(x) = \mathbb{1}\lbrace\xi _ {1} \le x \le \xi _ {2}\rbrace$ is used on a region where observations are dense and $\inf _ {x \in [\xi _ {1}, \xi _ {2}]} f(x) \gt 0$).

**Note.** Section 19.12 Cross-Validation Bandwidth Selection. Source passage: Ch_19/Ch_19.md, lines 487-499; manuscript p. 685-686.
