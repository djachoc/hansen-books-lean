[Econometrics: records](../README.md) / [`ch26`](README.md)

### Definition 26.1

**Depends on:** none

**Statement.**
**Definition 26.1** The **Type I Extreme Value** distribution function is

$$
    F(\varepsilon)=\exp (-\exp (-\varepsilon)) .
$$

**Note (addendum).** Mathematical completion: This is the standard maximum (Gumbel) form of `hansen_2022_probabilitystatistics :: Definition (3.24 Type I extreme value distribution)`: since $\varepsilon \mapsto e^{-\varepsilon}$ is $C^{\infty}$, strictly positive, and strictly decreasing from $+\infty$ to ${0}$ on $ℝ$, $F(\varepsilon) = \exp(-e^{-\varepsilon}) \in (0, 1)$ is a valid smooth CDF with $\lim _ {\varepsilon \to -\infty} F(\varepsilon) = 0$, $\lim _ {\varepsilon \to +\infty} F(\varepsilon) = 1$, and strictly positive log-concave Lebesgue density $f(\varepsilon) = F'(\varepsilon) = e^{-\varepsilon}\exp(-e^{-\varepsilon})$ ($\frac{d^{2}}{d\varepsilon^{2}}\log f(\varepsilon) = -e^{-\varepsilon} \lt 0$). Substituting $t = e^{-\varepsilon} \in (0, \infty)$ ($dt = -e^{-\varepsilon}\thinspace d\varepsilon$) yields its moment generating function $M _ {\varepsilon}(s) = \int _ {-\infty}^{\infty} e^{s\varepsilon}e^{-\varepsilon}\exp(-e^{-\varepsilon})\thinspace d\varepsilon = \int _ {0}^{\infty} t^{-s}e^{-t}\thinspace dt = \Gamma(1 - s)$ for $s \lt 1$ ($+\infty$ for $s \ge 1$), giving non-zero mean $𝔼[\varepsilon] = -\Gamma'(1) = \gamma _ {\mathrm{Euler}} \approx 0.5772$ (the Euler–Mascheroni constant) and variance $\mathop{\mathrm{var}}\nolimits[\varepsilon] = \frac{d^{2}}{ds^{2}}\log\Gamma(1 - s)\big\vert _ {s=0} = \sum _ {m=1}^{\infty} m^{-2} = \frac{\pi^{2}}{6}$; moreover, if $\varepsilon _ {1}, \varepsilon _ {2}$ are independent Type I extreme value, $\varepsilon _ {1} - \varepsilon _ {2}$ follows the standard logistic distribution (`hansen_2022_probabilitystatistics :: Result (3.24 extreme value transformations)`).

**Note.** Section 26.3 Multinomial Logit. Source passage: Ch_26/Ch_26.md, lines 59-63; manuscript p. 831.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
