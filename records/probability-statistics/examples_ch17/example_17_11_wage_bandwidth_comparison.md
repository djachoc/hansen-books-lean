[Probability and Statistics: records](../README.md) / [`examples_ch17`](README.md)

### Example (17.11 wage bandwidth comparison)

**Depends on:** Example (17.2 wage histograms), Definition (17.9 sample reference bandwidth rules), Procedure (17.10 Sheather-Jones bandwidth), Procedure (17.11 comparing candidate bandwidths)

**Statement.**
For example, take the empirical example presented at the beginning of this chapter, which are wages for the sub-sample of Asian women. There are $n=1149$ observations. Thus $n^{-1 / 5}=0.24$. The sample standard deviation is $s=20.6$. This means that the Gaussian optimal rule (17.15) is

$$
    h=s 1.06 n^{-1 / 5}=5.34 .
$$

The interquartile range is $\widehat{R}=18.8$. The robust estimate of standard deviation is $\widetilde{\sigma}=14.0$. The rule-of-thumb (17.17) is

$$
    h=0.9 s n^{-1 / 5}=3.08 .
$$

This is smaller than the Gaussian optimal bandwidth mostly because the robust standard deviation is much smaller than the sample standard deviation.

The Sheather-Jones bandwidth which solves (17.20) is $h=2.14$. This is significantly smaller than the other two bandwidths. This is because the empirical roughness estimate $\widehat{S} _ {2}$ is much larger than the normal reference value.

We estimate the density using these three bandwidths and the Gaussian kernel, and display the estimates in Figure 17.5. What we can see is that the estimate using the largest bandwidth (the Gaussian optimal) is the smoothest, and the estimate using the smallest bandwidth (Sheather-Jones) is the least smooth. The Gaussian optimal estimate understates the primary density mode, and overstates the left tail, relative to the other two. The Gaussian optimal estimate seems over-smoothed. The estimates using the rule-of-thumb and the Sheather-Jones bandwidth are reasonably similar, and the choice between the two may be made partly on aesthetics. The rule-of-thumb estimate produces a smoother estimate which may be more appealing to the eye, while the Sheather-Jones estimate produces more detail. My preference leans towards detail, and hence the Sheather-Jones bandwidth. This is the justification for the choice $h=2.14$ used for the density estimate which was displayed in Figure 17.3.

*[Figure 17.5: image not reproduced; see manuscript p. 349.]*
Figure 17.5: Choice of Bandwidth

**Referenced equations:**

$$
    h _ {r}=s 1.06 n^{-1 / 5} . \qquad (17.15)
$$

$$
    h _ {r}=0.9 \widetilde{\sigma} n^{-1 / 5} . \qquad (17.17)
$$

$$
    h=\left(\frac{R _ {K}}{\widehat{S} _ {2}\left(\widetilde{b} _ {2}(h)\right)}\right)^{1 / 5} n^{-1 / 5} . \qquad (17.20)
$$

**Note (printed slip).** The display giving 3.08 prints the sample standard deviation s. The stated bandwidth uses the robust scale 14.0 in (17.17).

**Note (addendum).** Mathematical completion: Verifying the reported numerical bandwidths at $n = 1149$: exact evaluation gives $1149^{-1/5} \approx 0.244307$ (rounded in the text to ${0.24}$), so with $s = 20.6$ the Gaussian reference rule (17.15) yields $20.6 \times 1.06 \times 1149^{-1/5} \approx 5.3347$ ($20.6 \times (4/3)^{1/5} \times 1149^{-1/5} \approx 5.3308$, reported as ${5.34}$ from unrounded sample $s$). With $\widehat{R} = 18.8$, `Definition (11.14 robust standard deviation estimator)` gives $\widehat{R}/1.34898 \approx 13.936$ ($\widehat{R}/1.35 \approx 13.926$, reported as $\widetilde{\sigma} = 14.0$). In the second display, $h = 0.9 s n^{-1/5} = 3.08$ contains a printed symbol slip ($s$ printed for $\widetilde{\sigma}$): $0.9 s n^{-1/5} \approx 4.529$, whereas evaluating (17.17) with $\widetilde{\sigma} = 14.0$ yields $0.9 \times 14.0 \times 1149^{-1/5} \approx 3.0783 \simeq 3.08$. Finally, solving (17.20) gives $h _ {\mathrm{SJ}} = 2.14 \lt 3.08 \lt 5.34$ because the strongly right-skewed CPS wage distribution has empirical second-derivative roughness $\widehat{S} _ 2(\widetilde{b} _ 2(2.14)) = \frac{(2\sqrt{\pi})^{-1}}{1149 \times 2.14^5} \approx 5.47 \times 10^{-6}$, which is ${13.9}$ times larger than the robust normal-reference roughness $\frac{3}{8\sqrt{\pi}}\widetilde{\sigma}^{-5} \approx 3.93 \times 10^{-7}$ and ${95.9}$ times larger than $\frac{3}{8\sqrt{\pi}}s^{-5} \approx 5.70 \times 10^{-8}$.

**Note.** Section 17.11 Recommendations for Bandwidth Selection. Source passage: Ch_17/Ch_17.md, lines 507-523, 527-528; manuscript p. 348-349.
