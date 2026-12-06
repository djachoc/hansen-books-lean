[Econometrics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.5

**Depends on:** Definition (15.4 multivariate Wold lag polynomial), Theorem 15.3

**Regime.** deterministic recursion relating Wold moving average matrices Theta_j (with Theta_0 = I_m) to autoregressive lag matrices A_l

**Delivers.** recursive identity Theta_j = sum\_{l=1}^j A_l Theta\_{j-l} for j >= 1

**Statement.**
**Theorem 15.5** For $j \geq 1, \Theta _ {j}=\sum _ {\ell=1}^{j} 𝑨 _ {\ell} \Theta _ {j-\ell}$.

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell} \qquad (15.3)
$$

$$
    𝑨(z)=𝑰 _ {m}-\sum _ {\ell=1}^{\infty} 𝑨 _ {\ell} z^{\ell} \qquad (15.4)
$$

**Proof.**
To see this, suppose for simplicity $a _ {0}=0$ and that the innovations satisfy $e _ {t}=0$ for $t \neq 0$. Then $Y _ {t}=0$ for $t\lt0$. Using the regression equation (15.4) for $t \geq 0$ we solve for each $Y _ {t}$. For $t=0$

$$
    Y _ {0}=e _ {0}=\Theta _ {0} e _ {0}
$$

where $\Theta _ {0}=𝑰 _ {m}$. For $t=1$

$$
    Y _ {1}=𝑨 _ {1} Y _ {0}=𝑨 _ {1} \Theta _ {0} e _ {0}=\Theta _ {1} e _ {0}
$$

where $\Theta _ {1}=𝑨 _ {1} \Theta _ {0}$. For $t=2$

$$
    Y _ {2}=𝑨 _ {1} Y _ {1}+𝑨 _ {2} Y _ {0}=𝑨 _ {1} \Theta _ {1} e _ {0}+𝑨 _ {2} \Theta _ {0} e _ {0}=\Theta _ {2} e _ {0}
$$

where $\Theta _ {2}=𝑨 _ {1} \Theta _ {1}+𝑨 _ {2} \Theta _ {0}$. For $t=3$

$$
    Y _ {3}=𝑨 _ {1} Y _ {2}+𝑨 _ {2} Y _ {1}+𝑨 _ {3} Y _ {0}=𝑨 _ {1} \Theta _ {2} e _ {0}+𝑨 _ {2} \Theta _ {1} e _ {0}+𝑨 _ {3} \Theta _ {0} e _ {0}=\Theta _ {3} e _ {0}
$$

where $\Theta _ {3}=𝑨 _ {1} \Theta _ {2}+𝑨 _ {2} \Theta _ {2}+𝑨 _ {2} \Theta _ {0}$. The coefficients satisfy the stated recursion as claimed.

**Note (printed slip).** In the derivation for $t = 3$, the text prints $\Theta _ 3 = 𝑨 _ 1 \Theta _ 2 + 𝑨 _ 2 \Theta _ 2 + 𝑨 _ 2 \Theta _ 0$; read $\Theta _ 3 = 𝑨 _ 1 \Theta _ 2 + 𝑨 _ 2 \Theta _ 1 + 𝑨 _ 3 \Theta _ 0$.

**Note (addendum).** Mathematical completion: Under `Theorem 15.3` (with $\sum _ {\ell=0}^{\infty} \Vert\Theta _ {\ell}\Vert \lt \infty$ and $\sum _ {\ell=1}^{\infty} \Vert 𝑨 _ {\ell}\Vert \lt \infty$, where $𝑨 _ {\ell} = 𝟎$ for $\ell \gt p$ in a finite-order $\mathop{\mathrm{VAR}}\nolimits(p){}$), the matrix power series $\Theta(z) = \sum _ {k=0}^{\infty} \Theta _ k z^k$ and $𝑨(z) = 𝑰 _ m - \sum _ {\ell=1}^{\infty} 𝑨 _ {\ell}z^{\ell}$ converge absolutely for all $\vert z\vert \le 1$ and satisfy $𝑨(z)\Theta(z) = 𝑰 _ m$ (Lütkepohl (2005, Section 2.1.2)). Forming the absolutely convergent Cauchy product on $\vert z\vert \le 1$ gives $𝑰 _ m = (𝑰 _ m - \sum _ {\ell=1}^{\infty} 𝑨 _ {\ell}z^{\ell})(\sum _ {k=0}^{\infty} \Theta _ k z^k) = \Theta _ 0 + \sum _ {j=1}^{\infty} \big(\Theta _ j - \sum _ {\ell=1}^j 𝑨 _ {\ell}\Theta _ {j-\ell}\big)z^j$. By uniqueness of power-series coefficients ($M _ j = \frac{1}{j!}\frac{d^j}{dz^j}[𝑨(z)\Theta(z)]\vert _ {z=0}$), the $z^0$ coefficient gives $\Theta _ 0 = 𝑰 _ m$ and the $z^j$ coefficient gives $\Theta _ j = \sum _ {\ell=1}^j 𝑨 _ {\ell}\Theta _ {j-\ell}$ for every integer $j \ge 1$ (and symmetrically $\Theta(z)𝑨(z) = 𝑰 _ m$ yields $\Theta _ j = \sum _ {\ell=1}^j \Theta _ {j-\ell}𝑨 _ {\ell}$). Equivalently, in the text's deterministic impulse simulation with $a _ 0 = 0$, $Y _ t = 0$ for $t \lt 0$, $e _ 0 \in ℝ^m$ arbitrary, and $e _ t = 0$ for $t \ne 0$, strong induction on $j \ge 0$ shows $Y _ j = \Theta _ j e _ 0$: at $j = 0$, $Y _ 0 = e _ 0 = \Theta _ 0 e _ 0$, and if $Y _ r = \Theta _ r e _ 0$ for $0 \le r \lt j$, then $Y _ j = \sum _ {\ell=1}^j 𝑨 _ {\ell}Y _ {j-\ell} = (\sum _ {\ell=1}^j 𝑨 _ {\ell}\Theta _ {j-\ell})e _ 0$; varying $e _ 0$ over the standard basis of $ℝ^m$ establishes $\Theta _ j = \sum _ {\ell=1}^j 𝑨 _ {\ell}\Theta _ {j-\ell}$ for all $j \ge 1$.

**Note.** The book's derivation appears immediately after the boxed statement, verifying the recursion for $t = 0, 1, 2, 3$ by setting $a _ 0 = 0$ and $e _ t = 0$ for $t \neq 0$. Section 15.4 Multivariate Wold Decomposition. Source passage: Ch_15/Ch_15.md, lines 134-134; proof lines 136-160; manuscript p. 515.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/VARRecursion.lean#L27-L60)
