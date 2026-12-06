[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.3 covariance of the regression score)

**Depends on:** Definition (7.1 linear projection coefficient)

**Statement.**
The random pairs $\left(Y _ {i}, X _ {i}\right)$ are i.i.d., meaning that they are independent across $i$ and identically distributed. Any function of $\left(Y _ {i}, X _ {i}\right)$ is also i.i.d. This includes $e _ {i}=Y _ {i}-X _ {i}^{\prime} \beta$ and the product $X _ {i} e _ {i}$. The latter is mean-zero $(𝔼[X e]=0)$ and has $k \times k$ covariance matrix

$$
    \Omega=𝔼\left[(X e)(X e)^{\prime}\right]=𝔼\left[X X^{\prime} e^{2}\right] .
$$

**Note (addendum).** Mathematical completion: For Borel-measurable $(Y, X)$ with $e = Y - X'\beta$, the regression score $U := Xe \in ℝ^{k}$ is Borel measurable; while `Assumption 7.1` guarantees $𝔼\Vert U\Vert \lt \infty$ and $𝔼[U] = 0$, well-posedness of the $k \times k$ covariance matrix $\Omega = \mathop{\mathrm{var}}\nolimits[Xe] = 𝔼[XX'e^{2}]$ requires the finite second score moment $𝔼\Vert U\Vert^{2} = 𝔼[\Vert X\Vert^{2}e^{2}] = \mathop{\mathrm{tr}}\nolimits(\Omega) \lt \infty$ (under which $\vert\Omega _ {j\ell}\vert \le (\Omega _ {jj}\Omega _ {\ell\ell})^{1/2} \le \mathop{\mathrm{tr}}\nolimits(\Omega) \lt \infty$). Whenever $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$, $\Omega$ is symmetric positive semidefinite ($v'\Omega v = 𝔼[(v'X)^{2}e^{2}] \ge 0$), and ${\Omega \gt 0}$ (`Matrix.PosDef`) holds if and only if $ℙ((v'X)e = 0) \lt 1$ for all $v \in ℝ^{k} \setminus \lbrace0\rbrace$ (guaranteed when $𝑸 _ {XX} \gt 0$ and $𝔼[e^{2} \mid X] \ge c \gt 0$ a.s.).

**Note.** Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 122-126; manuscript p. 165.
