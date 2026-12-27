# Scope of the result and prior literature

Public records checked through 27 December 2026 UTC. Research drafts can change. Edition-specific links are given where changes would affect a comparison.

## The implication already in the literature

The key earlier reference is [A. Sidi and D. S. Lubinsky, SIAM Journal on Numerical Analysis 20 (1983), 400–405](https://doi.org/10.1137/0720028). In their notation set the three indices of $D$ to $n,b,t$. Their [equation (1.5)](https://asidi.cswp.cs.technion.ac.il/wp-content/uploads/sites/142/2023/03/P019_SINUM.zeros_.Sidi-Lubinsky.pdf#page=1) becomes $x^{b-1}F_{n,b,t}(-x)$ on $x>0$. The auxiliary integer in their Section 2 is $\lceil t\rceil$ for $t>-1$. [Theorem 2.2](https://asidi.cswp.cs.technion.ac.il/wp-content/uploads/sites/142/2023/03/P019_SINUM.zeros_.Sidi-Lubinsky.pdf#page=3) gives exactly $\min(n,\lceil t\rceil)$ simple zeros in $0<x<1$, together with interlacing. Their proof credits the integer case to Sidi's 1980 paper.

Consequently, at $t>n-2$ and $b>0$ there are at least $n-1$ distinct real roots in degree $n$. A nonreal pair cannot fit. The remaining integer endpoint is classical. Passing to a zero shift and reversing the coefficients for reflected shifts give the sufficient part of the more recent questions. We use the earlier moment argument explicitly.

## Position of the more recent questions

| Source | Relation to this draft |
| --- | --- |
| [Jalowy, Kabluchko and Marynych, arXiv:2509.11248v1, Lemma 5.9 and Remarks 5.10–5.13](https://arxiv.org/pdf/2509.11248v1#page=26) | The proposed exponent bound $t\ge n$ is covered by the preceding observation. The semigroup in Remark 5.11 uses the binomial normalization. |
| [Schubr, LO-2026-0751, edition 1](https://research.luminaryoddities.org/LO-2026-0751/v/1/read) | The collision mechanism, cubic analysis, Laguerre limit and proposed threshold $n-2$ precede this draft. |
| [Schubr, LO-2026-0758, edition 3](https://research.luminaryoddities.org/LO-2026-0758/v/3/read) | The cubic and quartic results and large-shift analysis are prior work. Section 7 asks about the real zero set of the discriminant, its large-shift limit, a uniform threshold in $b$, and the exact number of nonreal zeros. Those four questions motivate Sections 2–6 here. |
| [Zero distribution of multiplicative Hermite and Laguerre polynomials, Definition 3.1](https://arxiv.org/pdf/2511.01456#page=7) | This definition uses a nonnegative integer exponent. The connection with Sidi polynomials under other names matters for searching the older literature. |

## What needs separate arguments

* The interval count leaves open how many remaining zeros are real outside the interval. Once two pairs can occur it also cannot settle multiple nonreal roots. The bound on the differentiated fractional linear transform and the zero-free strip address these two issues separately.
* The discriminant uses the usual leading-coefficient factor. In Section 5 the [Laguerre discriminant formula](https://dlmf.nist.gov/18.16.E20) gives the limiting constant after the change of variable. The normalized quartic discriminant has different scaling from the raw one.
* Section 6 concerns complex values of the exponent. Its limiting families have established links to [the deformed exponential](https://arxiv.org/abs/1709.04357) and [the Curie–Weiss model](https://doi.org/10.5802/ahl.227). [Sokal, 2014, slides 32–34](https://semflajolet.math.cnrs.fr/wp-content/uploads/2022/03/Sokal-slides-IHP.pdf#page=33) defined the binomial discriminant and its reduced version and recorded the factors at zero and one. For $q>1$ simplicity also follows from the connected ferromagnet theorem of Nishimori and Griffiths, as quoted by [Hou, Jiang and Newman, Proposition 1](https://arxiv.org/pdf/2208.00917#page=6). The elementary arguments about real and circular roots are supplied for completeness. The two limits for the nearest nonreal discriminant zero use these facts about the limiting family.

## Search limits

Searches included the authors and exact titles, subsequent citations of the 1983 paper, biorthogonality, numerical quadrature and Levin transformations, Sidi polynomials, shifted powers, alternating binomial sums, multiplicative Laguerre polynomials, finite free multiplicative powers, nonreal collisions and discriminants. The [Lubinsky–Sidi survey](https://lubinsky.math.gatech.edu/Research%20papers/BiorthogonalSurveyLubSidiAug30.pdf) helps connect the quadrature terminology to the polynomial family.

The search did not identify an earlier source proving the complete outside-interval count together with nonreal simplicity at every admissible real exponent. Nor did it locate the two distance-to-axis asymptotics. These are limited literature findings. Indexing delays, different terminology, unpublished results and inaccessible texts leave room for earlier work. No historical priority or peer-review status follows from machine verification.
