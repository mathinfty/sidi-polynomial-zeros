# The discriminant and zeros of Sidi polynomials

[Paper, 10 pages](zeros.pdf) · [TeX](zeros.tex) · [Literature notes](LITERATURE.md) · [Lean statement](Statements.lean) · [Verification](verification.txt)

For $n\ge2$, put

$$
F_{n,b,t}(z)=\sum_{k=0}^n\binom nk(b+k)^t z^k.
$$

Take $b>0$ and any real $t$, or $b=0$ and $t\ge0$ with $0^0=1$. The sign convention in the Lean files is $P_n(x;b,t)=(-1)^n F_{n,b,t}(-x)$ for $b\ge0$. The absolute-value version for $b\le-n$ is obtained by reversal.

## Results

* Put $m=\min(n,\max(0,\lceil t\rceil))$. There are $m$ simple zeros in $(-1,0]$. At the integers $0\le t<n$ the rest coincide at $-1$. At every other admissible exponent the exact number of nonreal zeros is $2\lfloor(n-m)/2\rfloor$. Every nonreal zero is simple.
* For $b>0$ the discriminant is an entire function of $t$. On division by $\prod_{j=0}^{n-2}(t-j)^{n-1-j}$ the quotient is entire and strictly positive on the real axis. The zero-shift continuation from $t>0$ omits the factor at $j=0$. The convention at $t=0$ is a separate value at that shift.
* Section 3 constructs an entire function from a Wronskian. A second representation as a positive integral over a simplex extends to arbitrary ordered positive nodes. The proof of zero-freeness on the full closed strip uses a single argument count and treats both signs of $t+1$.
* The discriminant has infinitely many nonreal zeros as a function of the exponent, even though the polynomial has no multiple nonreal roots at real exponents. The nearest nonreal discriminant zero lies at distance asymptotic to $2\pi/\log(1/b)$ for $b\downarrow0$, and to $\rho_n b^2$ for $b\to\infty$. Section 6 gives a finite algebraic prescription for $\rho_n$.
* The answers to [Schubr, edition 3, Section 7](https://research.luminaryoddities.org/LO-2026-0758/v/3/read) are in Sections 2–6. In the quartic limit the constant $108$ uses the normalization from Section 5 of that paper.

The implication $t\ge n-2$ for real-rootedness already follows from [Sidi and Lubinsky (1983), Theorem 2.2](https://asidi.cswp.cs.technion.ac.il/wp-content/uploads/sites/142/2023/03/P019_SINUM.zeros_.Sidi-Lubinsky.pdf#page=3) and elementary reductions. This includes the sufficient condition asked for in [Jalowy, Kabluchko and Marynych, Remark 5.10](https://arxiv.org/pdf/2509.11248#page=26). No priority claim is made for that implication.

## Scope of the machine checks

| File | Content |
| --- | --- |
| [Statements.lean](Statements.lean) | `BinomialPowers.alternating_binomial` gives the sharp equivalence in ordinary sum notation, including reflected shifts. |
| [ExactCount.lean](ExactCount.lean) | `negative_count`, `fractional_count` and `realCount_deficit` establish the total real count and equality of the counts with and without multiplicity in the nonintegral and negative cases. |
| [Jalowy.lean](Jalowy.lean) | `jalowy_kabluchko_marynych` and `shifted_powers` supply the two sufficient conditions. |
| [Crossings.lean](Crossings.lean), [Laplace.lean](Laplace.lean) | The lower bound uses sign changes and Rolle's theorem. The upper bound uses a positive integral after a fractional linear change of variable. |

The complex simplicity, discriminant, distance-to-axis and root-motion results are written proofs. The Lean development counts real roots and proves the real-rootedness criterion. Full replay checked 46,968 declarations including upstream dependencies. See [verification.txt](verification.txt) for details.

## Reproduction

Use Lean 4.36.0 and the following mathlib revision. With Git, elan and the toolchain available, run from this directory on Linux.

```bash
git clone https://github.com/leanprover-community/mathlib4.git mathlib
git -C mathlib checkout fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(cd mathlib && lake exe cache get)
bash verify.sh "$PWD/mathlib"
```

The script also accepts a Lean project containing that checkout under `.lake/packages/mathlib`. Optional replay uses a built [Lean4Lean checkout](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436), `leanexport` (format 3.1.0), `leanchecker` and `nanoda_bin` 0.4.17 on the search path.

```bash
LEAN4LEAN_DIR="$PWD/lean4lean" EXPORT=1 bash verify.sh "$PWD/mathlib"
```

Run the additional checks in this directory using Python 3.11 with assertions enabled. They require only the standard library.

```bash
python3 -B checks.py
python3 -B algebra.py
tectonic zeros.tex
```

[checks.py](checks.py) reconstructs [counts.json](counts.json) with outward-rounded integer interval operations. It verifies 1,038 samples of degrees 2 through 40, with exponents as low as $-301$. The input grid avoids the multiple-root cases. Scaling the variable by a power of two and dividing by $b^t$ preserve reality and multiplicity. The resulting coefficients are enclosed by rational arithmetic and integer square roots. A successful elimination of the Hermite matrix certifies full rank and computes the signature, equal to the number of distinct real roots. Indefinite two-by-two pivots are accepted only after the determinant is certified negative.

[algebra.py](algebra.py) compares three rational expansions for the Wronskian in 180 cases including 90 with nonuniform nodes, checks the three polynomial discriminants used for the explicit values of $\rho_n$ by exact interpolation, and tests the Laguerre discriminant formula in 145 cases. The sample tests do not establish universal assertions.

Run `sha256sum -c SHA256SUMS` on the original checkout before rebuilding. PDF bytes can depend on the TeX installation.

## Status

Anonymous research draft of 27 December 2026. AI assisted with the mathematics, writing, literature search and verification. No external peer review has taken place. A search of public literature cannot rule out all earlier proofs.
