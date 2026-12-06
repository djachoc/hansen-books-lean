[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.3

**Depends on:** Definition (13.8 t statistic for a mean), Definition 13.9

**Regime.** i.i.d. sample with finite mean and variance.

**Delivers.** Asymptotic size at the selected level for upper-tail, lower-tail and two-sided tests of a mean.

**Statement.**
**Theorem 13.3** If $X$ has finite mean $\mu$ and variance $\sigma^{2}$, then

1. The asymptotic t test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu\gt\mu _ {0}$ rejects if $T\gt Z _ {1-\alpha}$ where $Z _ {1-\alpha}$ is the $1-\alpha$ quantile of the standard normal distribution.
2. The asymptotic t test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu\lt\mu _ {0}$ rejects if $T\lt Z _ {\alpha}$.
3. The asymptotic t test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu \neq \mu _ {0}$ rejects if $\vert T\vert\gt Z _ {1-\alpha / 2}$.

These tests have asymptotic size $\alpha$.

**Proof.**
Again consider tests for the mean. The t-statistic for $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu\gt\mu _ {0}$ is

$$
    T=\frac{\bar{X} _ {n}-\mu _ {0}}{\sqrt{s^{2} / n}} .
$$

The statistic can also be constructed with $\widehat{\sigma}^{2}$ instead of $s^{2}$. The test rejects $ℍ _ {0}$ if $T\gt c$. This has size

$$
    ℙ\left[\text { Reject } ℍ _ {0} \mid F _ {0}\right]=ℙ\left[T\gt c \mid F _ {0}\right]
$$

which is generally unknown. However, since $T$ is asymptotically standard normal, as $n \rightarrow \infty$

$$
    ℙ\left[T\gt c \mid F _ {0}\right] \rightarrow ℙ[\mathrm{N}(0,1)\gt c]=1-\Phi(c) .
$$

This suggests using the critical value $c=Z _ {1-\alpha}$ from the normal distribution. For $n$ reasonably large (e.g. $n \geq 60$) this is essentially the same as using student-t quantiles.

The test "Reject $ℍ _ {0}$ if $T\gt Z _ {1-\alpha}$" does not control the exact size of the test. Instead it controls the asymptotic (large sample) size of the test.

**Note (addendum).** Mathematical completion: Assume $(X _ {1}, \dots, X _ {n})$ are i.i.d. with finite mean $\mu$, **strictly positive** finite variance $0 \lt \sigma^{2} = \mathop{\mathrm{var}}\nolimits[X] \lt \infty$, $n \ge 2$ (with any measurable finite convention on $\lbrace s^{2} = 0\rbrace$), and $\alpha \in (0, 1)$ (compare `hansen_2022_econometrics :: Theorem 9.1` and `hansen_2022_econometrics :: Definition (9.4 one-sided t tests)`). Positivity $\sigma^{2} \gt 0$ is essential: if $X = \mu _ {0}$ a.s. ($\sigma^{2} = 0$), then $\bar{X} _ {n} = \mu _ {0}$ and $s^{2} = 0$ for all $n$, leaving $T = 0/0$ undefined (and setting $T := 0$ yields rejection probability ${0 \ne \alpha}$ for $\alpha \lt 1/2$). *Complete proof for parts 1--3*: Under $\mu = \mu _ {0}$ with $0 \lt \sigma^{2} \lt \infty$, `Theorem 8.3` gives $\sqrt{n}(\bar{X} _ {n} - \mu _ {0})/\sigma \xrightarrow{d} Z \sim \mathrm{N}(0, 1)$, while `Theorem 7.4` applied to $X _ {i}$ and $X _ {i}^{2}$ plus `Theorem 7.7` give $\widehat{\sigma}^{2} = \frac{1}{n}\sum _ {i=1}^{n}X _ {i}^{2} - \bar{X} _ {n}^{2} \xrightarrow{p} \sigma^{2} \gt 0$ and $s^{2} = \frac{n}{n-1}\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2} \gt 0$ (so $ℙ[s^{2} \gt 0] \to 1$ and $\sqrt{s^{2}/\sigma^{2}} \xrightarrow{p} 1$). By `Theorem 8.7` (Slutsky), $T \xrightarrow{d} Z \sim \mathrm{N}(0, 1)$ (whether formed with $s^{2}$ or $\widehat{\sigma}^{2}$; at $n = 60$, $q _ {0.975}(t _ {59}) \approx 2.0010$ vs $Z _ {0.975} \approx 1.9600$). Since $\Phi$ is continuous everywhere on $ℝ$, `Definition 8.1` (Portmanteau; van der Vaart (1998, Lemma 2.2)) and `Theorem 8.6` (CMT; van der Vaart (1998, Theorem 2.3)) give: (1) $ℙ[T \gt Z _ {1-\alpha} \mid F _ {0}] \to 1 - \Phi(Z _ {1-\alpha}) = \alpha$; (2) $-T \xrightarrow{d} -Z \sim \mathrm{N}(0, 1)$, so $ℙ[T \lt Z _ {\alpha} \mid F _ {0}] = ℙ[-T \gt Z _ {1-\alpha} \mid F _ {0}] \to \alpha$; and (3) $\vert T\vert \xrightarrow{d} \vert Z\vert$, whose CDF $(2\Phi(u) - 1)\mathbb{1}\lbrace u \ge 0\rbrace$ is continuous at $Z _ {1-\alpha/2} \gt 0$, giving $ℙ[\vert T\vert \gt Z _ {1-\alpha/2} \mid F _ {0}] \to 2(1 - \Phi(Z _ {1-\alpha/2})) = \alpha$. Against any fixed alternative $\mu \ne \mu _ {0}$ in the corresponding rejection direction, $\vert T\vert \xrightarrow{p} +\infty$ so power ${\to 1}$ (`hansen_2022_econometrics :: Theorem 9.8`), while under Pitman local alternatives $\mu _ {n} = \mu _ {0} + h/\sqrt{n}$, $T \xrightarrow{d} \mathrm{N}(h/\sigma, 1)$ with Pitman asymptotic relative efficiency slope $1/\sigma$ (van der Vaart (1998, Theorem 14.7); van der Vaart (1998, Example 14.9); van der Vaart (1998, Example 15.8); `hansen_2022_econometrics :: Theorem 9.10`).

**Note.** The discussion before Definition 13.9 takes the limit of the upper-tail rejection probability for the studentized sample mean. Section 13.9 Asymptotic t-test. Source passage: Ch_13/Ch_13.md, lines 367-373; proof lines 339-359; manuscript p. 284.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L277-L453). Also: [`theorem_13_3_pi_asymptoticSize`](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L505-L542), [`theorem_13_3_pi`](../../../lean/Hansen_PSE/Ch13/AsymptoticTAndNeymanPearson.lean#L455-L503)
