[Probability and Statistics: records](../README.md) / [`examples_ch14`](README.md)

### Example (14.3 comparison of 95 percent intervals)

**Depends on:** Definition (14.3 default 95 percent interval), Definition (14.3 normal-based interval), Definition (14.3 Student-based interval)

**Statement.**
The default interval (14.1) is similar to the intervals (14.2) and (14.3) for $\alpha=0.05$.
The interval (14.2) is slightly smaller since $Z _ {0.975}=1.96$. The student-based interval (14.3) is identical for $r=59$, larger for $r\lt59$, and slightly smaller for $r\gt59$.
Thus (14.1) is a simplified approximation to (14.2) and (14.3).

**Referenced equations:**

$$
    C=[\widehat{\theta}-2 s(\widehat{\theta}), \quad \widehat{\theta}+2 s(\widehat{\theta})] . \qquad (14.1)
$$

$$
    C=\left[\widehat{\theta}-Z _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+Z _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.2)
$$

$$
    C=\left[\widehat{\theta}-q _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+q _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.3)
$$

**Note (addendum).** The text says the Student interval (14.3) is identical to the default interval (14.1) for $r=59$ and slightly smaller for $r\gt59$. This holds only to rounding: the 0.975 Student quantile is about 2.0010 at $r=59$ and 2.0003 at $r=60$, both slightly above 2, and it first falls below 2 at $r=61$ (about 1.9996).

**Note (addendum).** Mathematical completion: Complementing the rounding remark above ($q _ {0.975}(59) \approx 2.00100$, $q _ {0.975}(60) \approx 2.00030$, and $q _ {0.975}(61) \approx 1.99962 \lt 2$; `hansen_2022_econometrics :: Theorem 5.10`), we give a self-contained proof for all real degrees of freedom $0 \lt r _ {1} \lt r _ {2} \lt \infty$ and $\alpha \in (0, 1)$ that $q _ {1-\alpha/2}(r _ {1}) \gt q _ {1-\alpha/2}(r _ {2}) \gt Z _ {1-\alpha/2}$ (Ghosh (1973)). By `Theorem 5.20` and `Result (3.17 gamma special cases and rescaling)`, for any $r \gt 0$ and $x \gt 0$, conditioning $t _ {r} = Z/\sqrt{Q _ {r}/r}$ on $Q _ {r} \sim \mathop{\mathrm{Gamma}}\nolimits(r/2, 1/2)$ ($Z \sim \mathrm{N}(0, 1)$ independent of $Q _ {r}$) gives $2G _ {r}(x) - 1 = ℙ[\vert t _ {r}\vert \le x] = 𝔼[\psi(Q _ {r}/r)]$, where $\psi(u) := 2\Phi(xu^{1/2}) - 1$ on $(0, \infty)$ has derivatives $\psi'(u) = xu^{-1/2}\phi(xu^{1/2}) \gt 0$ and $\psi''(u) = -\frac{1}{2}xu^{-3/2}\phi(xu^{1/2})(1 + x^{2}u) \lt 0$, so $\psi$ is strictly concave on $(0, \infty)$. For $0 \lt r _ {1} \lt r _ {2}$, write $Q _ {r _ {2}} = Q _ {r _ {1}} + W$ with independent $Q _ {r _ {1}} \sim \mathop{\mathrm{Gamma}}\nolimits(r _ {1}/2, 1/2)$ and $W \sim \mathop{\mathrm{Gamma}}\nolimits((r _ {2} - r _ {1})/2, 1/2)$; standard Beta–Gamma independence gives $Q _ {r _ {1}}/Q _ {r _ {2}} \sim \mathop{\mathrm{Beta}}\nolimits(r _ {1}/2, (r _ {2} - r _ {1})/2)$ independent of $Q _ {r _ {2}}$ with mean $r _ {1}/r _ {2}$ and non-degenerate conditional law given $Q _ {r _ {2}}$, so $𝔼[Q _ {r _ {1}}/r _ {1} \mid Q _ {r _ {2}}] = Q _ {r _ {2}}/r _ {2}$. Applying strict Jensen's inequality (`Theorem 2.9`) conditionally given $Q _ {r _ {2}}$ and then unconditionally with $𝔼[Q _ {r _ {2}}/r _ {2}] = 1$ yields $2G _ {r _ {1}}(x) - 1 = 𝔼[𝔼[\psi(Q _ {r _ {1}}/r _ {1}) \mid Q _ {r _ {2}}]] \lt 𝔼[\psi(Q _ {r _ {2}}/r _ {2})] = 2G _ {r _ {2}}(x) - 1 \lt \psi(1) = 2\Phi(x) - 1$ for every $x \gt 0$. Inverting these strictly increasing CDFs at $1 - \alpha \in (0, 1)$ proves $q _ {1-\alpha/2}(r _ {1}) \gt q _ {1-\alpha/2}(r _ {2}) \gt Z _ {1-\alpha/2}$ (with $\lim _ {r \to \infty} q _ {1-\alpha/2}(r) = Z _ {1-\alpha/2}$ by van der Vaart (1998, Lemma 21.2), here $Z _ {0.975} \approx 1.95996$), and strict set inclusion between (14.2) and (14.3) holds if and only if $s(\widehat{\theta}) \gt 0$ (whereas if $s(\widehat{\theta}) = 0$, all three intervals collapse to $\lbrace\widehat{\theta}\rbrace$).

**Note.** Section 14.3 Simple Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 61-63; manuscript p. 297.

**Note (references).** (1) Ghosh, B. K. (1973): “Some monotonicity theorems for χ², F and t distributions with applications,” *Journal of the Royal Statistical Society: Series B*, 35, 480-492. · [DOI 10.1111/j.2517-6161.1973.tb00976.x](https://doi.org/10.1111/j.2517-6161.1973.tb00976.x) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
