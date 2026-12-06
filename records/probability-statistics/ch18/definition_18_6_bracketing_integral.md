[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Definition (18.6 bracketing integral)

**Depends on:** Definition (18.4 Lr and Lr(Q) function norms), Definition 18.4

**Statement.**
We define the **bracketing integral** as

$$
    J _ {[]}\left(\delta, L _ {2}\right)=\int _ {0}^{\delta} \sqrt{\log N _ {[]}\left(x, L _ {2}\right)} d x.
$$

This integral is finite and decreases to zero as ${\delta \rightarrow 0}$ if the bracketing numbers $N _ {[]}\left(\epsilon, L _ {2}\right)$ do not increase to infinity as ${\epsilon \rightarrow 0}$ too quickly.
A sufficient condition for $J _ {[]}\left(\delta, L _ {2}\right)\lt\infty$ is that $N _ {[]}\left(\epsilon, L _ {2}\right) \leq O\left(\epsilon^{-\rho}\right)$ for some ${0\lt\rho\lt\infty}$. Such rates are called **Euclidean** by Pollard (1990) and **polynomial** by van der Vaart (1998).

**Note (addendum).** Mathematical completion: Because $x \mapsto N _ {[]}(x, L _ {2}) \in \lbrace1, 2, \dots\rbrace \cup \lbrace\infty\rbrace$ is monotone nonincreasing on $(0, \infty)$ when $\Theta \ne \emptyset$, $x \mapsto \sqrt{\log N _ {[]}(x, L _ {2})} \in [0, \infty]$ is Borel measurable and nonnegative, making $J _ {[]}(\delta, L _ {2}) \in [0, \infty]$ well-defined for all ${\delta \gt 0}$; if $J _ {[]}(\delta _ {0}, L _ {2}) \lt \infty$ for some $\delta _ {0} \gt 0$, Theorem A.26 yields $\lim _ {\delta \downarrow 0}J _ {[]}(\delta, L _ {2}) = 0$. To verify the stated polynomial ('Euclidean' in the sense of Nolan and Pollard (1987, Definition 8)) criterion, suppose $N _ {[]}(x, L _ {2}) \le C x^{-\rho}$ for $x \in (0, \delta]$ with $C \ge 1$ and ${0 \lt \rho \lt \infty}$: on $(0, \delta \wedge 1]$, $\sqrt{\log N _ {[]}(x, L _ {2})} \le \sqrt{\log C} + \sqrt{\rho\log(1/x)}$, and the substitution $u = \sqrt{\log(1/x)}$ ($x = e^{-u^{2}}$, $dx = -2u e^{-u^{2}}\thinspace du$) gives $\int _ {0}^{1}\sqrt{\log(1/x)}\thinspace dx = \int _ {0}^{\infty}2u^{2}e^{-u^{2}}\thinspace du = \sqrt{\pi}/2 \lt \infty$ via Theorem A.21 and Theorem A.27 (more generally, $N _ {[]}(x, L _ {2}) \le \exp(C x^{-\alpha})$ gives $J _ {[]}(\delta, L _ {2}) \lt \infty$ whenever ${0 \lt \alpha \lt 2}$).

**Note.** Section 18.6 Functional Central Limit Theory. Source passage: Ch_18/Ch_18.md, lines 255-262; manuscript p. 365.

**Note (references).** (1) Nolan, D. and Pollard, D. (1987). "U-processes: rates of convergence." The Annals of Statistics, 15(2), 780-799. · [DOI 10.1214/aos/1176350374](https://doi.org/10.1214/aos/1176350374) (2) Pollard, David (1990): *Empirical Processes: Theory and Applications*, Institute of Mathematical Statistics. · [DOI 10.1214/cbms/1462061091](https://doi.org/10.1214/cbms/1462061091) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
