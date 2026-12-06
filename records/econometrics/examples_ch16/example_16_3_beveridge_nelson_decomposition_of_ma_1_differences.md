[Econometrics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.3 Beveridge-Nelson decomposition of MA(1) differences)

**Depends on:** Theorem 16.2

**Statement.**
As an example, take the MA(1) case $\Delta Y _ {t}=e _ {t}+\Theta _ {1} e _ {t-1}$. This has decomposition $\Delta Y _ {t}=\left(𝑰 _ {m}+\Theta _ {1}\right) e _ {t}-$ $\Theta _ {1}\left(e _ {t}-e _ {t-1}\right)$. In this case $U _ {t}=-\Theta _ {1} e _ {t}$.

**Note (addendum).** Mathematical completion: For $\Theta(z) = 𝑰 _ {m} + \Theta _ {1}z$ ($\Theta _ {0} = 𝑰 _ {m}$, $\Theta _ {\ell} = 0$ for ${\ell \ge 2}$), the Beveridge–Nelson formula (16.3)–(16.4) gives $\Theta(1) = 𝑰 _ {m} + \Theta _ {1}$, $\Theta _ {0}^{\ast} = -\sum _ {\ell=1}^{\infty}\Theta _ {\ell} = -\Theta _ {1}$, and $\Theta _ {j}^{\ast} = 0$ for all $j \ge 1$, trivially satisfying (16.1) ($\sum _ {j=0}^{\infty}\Vert\Theta _ {j}^{\ast}\Vert = \Vert\Theta _ {1}\Vert \lt \infty$). Summing $\Delta Y _ {t} = (𝑰 _ {m} + \Theta _ {1})e _ {t} - \Theta _ {1}(e _ {t} - e _ {t-1})$ from ${1}$ to $t$ yields the explicit levels decomposition $Y _ {t} = (𝑰 _ {m} + \Theta _ {1})\sum _ {i=1}^{t}e _ {i} - \Theta _ {1}e _ {t} + (Y _ {0} + \Theta _ {1}e _ {0})$ ($V _ {0} = Y _ {0} - U _ {0} = Y _ {0} + \Theta _ {1}e _ {0}$). Note that $Y _ {t}$ has a genuine non-degenerate permanent random-walk component if and only if $(𝑰 _ {m} + \Theta _ {1})\Sigma(𝑰 _ {m} + \Theta _ {1})^{\prime} \ne 0$ (in the scalar case with $\sigma^{2} \gt 0$, $\Theta _ {1} \ne -1$; at the non-invertible unit MA root $\Theta _ {1} = -1$, $\Theta(1) = 0$ so $S _ {t} \equiv 0$ and $\Delta Y _ {t} = \Delta e _ {t}$ is over-differenced `Definition (16.5 over-differenced process)`).

**Note.** Illustrates the Beveridge-Nelson decomposition explicitly for an $\mathop{\mathrm{MA}}\nolimits(1)$ difference process $\Delta Y _ t = e _ t + \Theta _ 1 e _ {t-1}$. Section 16.3 Beveridge-Nelson Decomposition. Source passage: Ch_16/Ch_16.md, lines 160-160; manuscript p. 553.
