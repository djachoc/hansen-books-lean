[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.8 quantile regression covariance matrix estimators)

**Depends on:** Definition (24.6 quantile regression estimator), Definition (24.7 quantile regression error density), Definition (24.7 quantile independence)

**Statement.**
There are multiple methods to estimate the asymptotic covariance matrix $𝑽 _ {\tau}$. The easiest is based on the quantile independence assumption, leading to

$$
    \begin{aligned}
    \widehat{𝑽} _ {\tau}^{0} & =\tau(1-\tau) \widehat{f} _ {\tau}(0)^{-2} \widehat{𝑸}^{-1} \cr
    \widehat{𝑸} & =\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} .
    \end{aligned}
$$

where $\widehat{f} _ {\tau}(0)^{-2}$ is a nonparametric estimator of $f _ {\tau}(0)^{-2}$. For the latter there are several proposed methods. One uses a difference in the distribution function of $Y$. A second uses a nonparametric estimator of $f _ {\tau}(0)$.

An estimator of $𝑽 _ {\tau}^{c}$ assuming correct specification is

$$
    \widehat{𝑽} _ {\tau}^{c}=\tau(1-\tau) \widehat{𝑸} _ {\tau}^{-1} \widehat{𝑸} \widehat{𝑸} _ {\tau}^{-1}
$$

where $\widehat{𝑸} _ {\tau}$ is a nonparametric estimator of $𝑸 _ {\tau}$. A feasible choice given a bandwidth $h$ is

$$
    \widehat{𝑸} _ {\tau}=\frac{1}{2 n h} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mathbb{1}\left\lbrace\left\vert\widehat{e} _ {i}\right\vert\lt h\right\rbrace .
$$

An estimator of $𝑽 _ {\tau}$ allowing misspecification is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\tau} &=\widehat{𝑸} _ {\tau}^{-1} \widehat{\Omega} _ {\tau} \widehat{𝑸} _ {\tau}^{-1} \cr
    \widehat{\Omega} _ {\tau} &=\frac{1}{h} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\psi} _ {i \tau}^{2} \cr
    \widehat{\psi} _ {i \tau} &=\tau-\mathbb{1}\left\lbrace Y _ {i}\lt X _ {i}^{\prime} \widehat{\beta} _ {\tau}\right\rbrace .
    \end{aligned}
$$

**Note (printed slip).** The display for the misspecification-robust estimator prints $\text{"}\widehat{\Omega} _ {\tau}=\frac{1}{h} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\psi} _ {i \tau}^{2}$"; read $\text{"}\frac{1}{n}$" in place of $\text{"}\frac{1}{h}$", as $\Omega _ {\tau}=𝔼[X X^{\prime}\psi _ {\tau}^{2}]$ involves no kernel bandwidth.

**Note (addendum).** Mathematical completion (PSD structure and consistency rates for Powell's sandwich estimator): Both $\widehat{𝑸} _ {\tau} \ge 0$ and (correcting $\frac{1}{h}$ to $\frac{1}{n}$) $\widehat{\Omega} _ {\tau} = n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\widehat{\psi} _ {i\tau}^{2} \ge 0$ are symmetric positive semidefinite, with $\widehat{𝑸} _ {\tau}$ nonsingular w.p.a. 1 whenever $\widehat{𝑸} _ {\tau} \xrightarrow{p} 𝑸 _ {\tau} \gt 0$. Under `Theorem 24.4` plus $𝔼\Vert X\Vert^{4} \lt \infty$, write Powell's (1991) rectangular-kernel Hessian estimator with bandwidth $h = h _ {n} \gt 0$ as $\widehat{𝑸} _ {\tau} = \widetilde{𝑸} _ {\tau} + (\widehat{𝑸} _ {\tau} - \widetilde{𝑸} _ {\tau})$ where $\widetilde{𝑸} _ {\tau} := (2nh _ {n})^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\mathbb{1}\lbrace\vert e _ {i}\vert \lt h _ {n}\rbrace$. First, as $h _ {n} \to 0$, continuity of $u \mapsto f _ {\tau}(u \mid X) \le D$ at ${0}$ and DCT give $𝔼[\widetilde{𝑸} _ {\tau}] = 𝔼\bigl[XX^{\prime}(2h _ {n})^{-1}\int _ {-h _ {n}}^{h _ {n}}f _ {\tau}(u \mid X)\thinspace du\bigr] \to 𝑸 _ {\tau}$, while $\mathop{\mathrm{var}}\nolimits(\widetilde{Q} _ {\tau,j\ell}) \le (4nh _ {n}^{2})^{-1}𝔼[\Vert X\Vert^{4}ℙ[\vert e\vert \lt h _ {n} \mid X]] \le D𝔼\Vert X\Vert^{4}/(2nh _ {n}) \to 0$ whenever $nh _ {n} \to \infty$, so $\widetilde{𝑸} _ {\tau} \xrightarrow{p} 𝑸 _ {\tau}$. Second, since $\vert\mathbb{1}\lbrace\vert\widehat{e} _ {i}\vert \lt h _ {n}\rbrace - \mathbb{1}\lbrace\vert e _ {i}\vert \lt h _ {n}\rbrace\vert \le \mathbb{1}\bigl\lbrace\bigl\vert\vert e _ {i}\vert - h _ {n}\bigr\vert \le \Vert X _ {i}\Vert\Vert\widehat{\beta} _ {\tau} - \beta _ {\tau}\Vert\bigr\rbrace$ and $\Vert\widehat{\beta} _ {\tau} - \beta _ {\tau}\Vert = O _ {p}(n^{-1/2})$, on $\lbrace\Vert\widehat{\beta} _ {\tau} - \beta _ {\tau}\Vert \le Mn^{-1/2}\rbrace$ Markov's inequality bounds $\Vert\widehat{𝑸} _ {\tau} - \widetilde{𝑸} _ {\tau}\Vert$ in expectation by $(2h _ {n})^{-1}𝔼[\Vert X\Vert^{2}\cdot 4DMn^{-1/2}\Vert X\Vert] = 2DM𝔼\Vert X\Vert^{3}/(\sqrt{n}h _ {n}) \to 0$ under $h _ {n} \to 0$ and $nh _ {n}^{2} \to \infty$ (Powell (1991); compare Newey and McFadden (1994, Theorem 7.4)); using VC-subgraph maximal inequalities on $\lbrace\mathbb{1}\lbrace\vert Y - X^{\prime}\beta\vert \lt h\rbrace\rbrace$ and the interval-width identity $(2h _ {n})^{-1}\int _ {-h _ {n}+X^{\prime}b}^{h _ {n}+X^{\prime}b}f _ {\tau}(u \mid X)\thinspace du \to f _ {\tau}(0 \mid X)$ as $h _ {n}, \Vert b\Vert \to 0$ relaxes the rate to $h _ {n} \to 0$ and $nh _ {n}/\log n \to \infty$ (Kato (2012, Theorem 1)). Finally, under $𝔼\Vert X\Vert^{2} \lt \infty$ and $ℙ[e = 0 \mid X] = 0$ a.s., $\vert\widehat{\psi} _ {i\tau}^{2} - \psi _ {i\tau}^{2}\vert \le 2\mathbb{1}\lbrace\vert e _ {i}\vert \le \Vert X _ {i}\Vert\Vert\widehat{\beta} _ {\tau} - \beta _ {\tau}\Vert\rbrace$ yields $\widehat{\Omega} _ {\tau} \xrightarrow{p} \Omega _ {\tau}$, so `Theorem 6.6` gives $\widehat{𝑽} _ {\tau} \xrightarrow{p} 𝑽 _ {\tau}$ and (under correct specification) $\widehat{𝑽} _ {\tau}^{c} \xrightarrow{p} 𝑽 _ {\tau}^{c}$.

**Note.** Here $\widehat{e} _ {i}$ in $\widehat{𝑸} _ {\tau}$ denotes the quantile regression residual $\widehat{e} _ {i}(\tau)=Y _ {i}-X _ {i}^{\prime}\widehat{\beta} _ {\tau}$. Section 24.8 Covariance Matrix Estimation. Source passage: Ch_24/Ch_24.md, lines 372-403; manuscript p. 799-800.

**Note (references).** (1) Kato, Kengo (2012): “Asymptotic normality of Powell's kernel estimator,” *Annals of the Institute of Statistical Mathematics*, 64, 255-273. · [DOI 10.1007/s10463-010-0310-9](https://doi.org/10.1007/s10463-010-0310-9) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) Powell, James L. (1991): “Estimation of monotonic regression models under quantile restrictions,” in William A. Barnett, James Powell, and George Tauchen (editors) *Nonparametric and Semiparametric Methods in Econometrics and Statistics*, Cambridge University Press. · [ISBN 0-521-37090-6](https://openlibrary.org/isbn/0521370906)
