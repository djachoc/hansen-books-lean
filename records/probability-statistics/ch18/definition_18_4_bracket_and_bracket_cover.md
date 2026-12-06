[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Definition (18.4 bracket and bracket cover)

**Depends on:** Definition (18.2 sample average function), Definition (18.4 Lr and Lr(Q) function norms)

**Statement.**
The bracketing approach makes a different type of approximation. We say that a function $h(x) \in ℝ$ is **bracketed** by the functions $\ell(x)$ and $u(x)$ if $\ell(x) \leq h(x) \leq u(x)$ for all $x \in 𝒳$. Given a pair of functions $\ell$ and $u$, the **bracket** $[\ell, u]$ is the set of all functions $h$ which satisfy $\ell(x) \leq h(x) \leq u(x)$ for all $x \in 𝒳$. It is an $\epsilon$**-**$L _ {r}(Q)$-**bracket** if $\Vert u(X)-\ell(X)\Vert _ {Q, r} \leq \epsilon$. We say that a set of brackets $\left[\ell _ {j}, u _ {j}\right]$ **covers** $\Theta$ if for all $\theta \in \Theta$, $g(x, \theta)$ is bracketed by $\left[\ell _ {j}, u _ {j}\right]$ for some $j$. The bracketing functions $\ell(x)$ and $u(x)$ do not need to be members of the function class $g(x, \theta)$.

**Note (addendum).** Mathematical completion: Well-posedness requires the lower and upper functions $\ell, u : 𝒳 \to ℝ$ to be Borel measurable (and in $ℒ^{r}(Q)$ so that $\ell(X), u(X)$ have finite $r$-th moments when forming $\epsilon\text{-}L _ {r}(Q)$-brackets, with $N _ {[]}(\epsilon, L _ {r}(Q)) = \infty$ in Definition 18.4 when no finite bracket cover exists). Note that bracketing is defined here for scalar-valued functions $g : 𝒳 \times \Theta \to ℝ$ (for vector-valued $g = (g^{(1)}, \dots, g^{(d)})^{\prime}$, brackets are applied coordinatewise), and whenever $g$ admits a measurable envelope $G$, replacing $[\ell, u]$ by $[\max(\ell, -G), \min(u, G)]$ preserves $\tilde{\ell}(x) \le g(x, \theta) \le \tilde{u}(x)$, enforces $\vert\tilde{\ell}(x)\vert, \vert\tilde{u}(x)\vert \le G(x)$, and satisfies $0 \le \tilde{u}(x) - \tilde{\ell}(x) \le u(x) - \ell(x)$.

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 136-136; manuscript p. 360.
