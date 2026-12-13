# FourRows · Joint algebraic independence in Lean 4

**Li Xiang** · Lean 4.34.1 · [Theorem](FourRows.lean) · [Audit](Audit.lean) · [Verification record](verification.txt) · [Sources and changes](vendor/README.md)

The theorem `FourRows.joint_independence` concerns a single family over the field of complex algebraic numbers. Its index is a disjoint union.

- $\pi$ and the real logarithm of every prime
- $\Gamma(a/d)$ for the explicit set of reduced fractions below
- $\zeta(3),\zeta(5),\zeta(7),\ldots$
- $\beta(2),\beta(4),\beta(6),\ldots$, with $\beta(s)=\sum_{r\ge0}(-1)^r/(2r+1)^s$

[FourRows.lean](FourRows.lean) also states `FourRows.no_polynomial_relation` for every nonzero multivariate polynomial with algebraic coefficients. For an arbitrary indexed family of nonintegral rational Gamma arguments, [`FourRows.joint_iff_finite_matrices`](FourRows/Joint.lean) gives a necessary and sufficient condition. For each finite set of labels and every positive common denominator $N$, the columns

$$
u\longmapsto \{u x_j\}-\tfrac12,\qquad u\in(\mathbb Z/N\mathbb Z)^\times
$$

must be linearly independent over $\mathbb Q$. Braces denote fractional part. The explicit selection below needs no rank computation.

## Reproduce

Install Git, Python 3.10 or later and [Elan](https://github.com/leanprover/elan). The Python scripts use only the standard library.

```sh
git clone https://github.com/lixiang90/FourRows-Lean.git
cd FourRows-Lean
python prepare.py --mathlib-cache
python verify.py
```

The first command inside the checkout verifies and expands the bundled Lean sources and downloads the Mathlib cache. Omit `--mathlib-cache` to let Lake build missing packages. Elan and Lake need network access for missing toolchains and packages. Keep the checked-in manifest. The initial build can take many hours and substantial RAM and disk space. The verification script defaults to `LEAN_NUM_THREADS=1`. Leave this setting in place on memory-constrained machines. The Lean memory setting in [lakefile.lean](lakefile.lean) is a soft limit. See also the [upstream Linux note on memory mapping](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/README.md#technical-note-mmap).

`verify.py` checks the generated OAI sources against the pinned hashes and permitted changes, runs `lake build FourRows`, then runs [Audit.lean](Audit.lean). The audit prints three types and thirteen axiom reports. Verification fails if a requested report is missing or mentions an axiom outside `propext`, `Classical.choice` and `Quot.sound`. The result is a Lean build and an axiom audit. It does not include a separate external kernel replay.

For smaller checks, run `python verify.py --weights` or `python verify.py --gamma`. A separate `openai/math` checkout is optional. See the [source record](vendor/README.md) for the ten modified upstream modules and the exact scope of the build.

## Which Gamma arguments occur?

[Table.lean](FourRows/Table.lean) defines `Point`, `CRT.oriented` and `CRT.offered`. For $d\ge3$ consider a unit $b$ modulo $d$, using least positive residues at each exact prime power $q=p^v$ dividing $d$. Put $r=q/p$.

1. At $q=2$ no residue is allowed.
2. For an odd prime or $q=4$, let $s=\lfloor(q-1)/2\rfloor$. Keep $s$ as a singleton. For each $1\le t<s$, keep $t$ as positive and $q-t$ as negative.
3. For $r>2$, keep $t+jr$ as positive when $0<2t<r$, $p\nmid t$ and $0\le j\le p-2$. Keep their negatives as negative. There are no singletons here.

Require every coordinate to be kept. In increasing order of primes, the first coordinate that is not a singleton must be positive. If all are singletons, the number of coordinates must be odd. Each such $b$ contributes $\min(b,d-b)/d$. The prime and denominator-four shortcuts in `offered` give precisely this rule. All fractions $a/p$ with $1\le a\le(p-1)/2$ for odd primes occur. Examples include $1/4$, $1/8$, $1/9$, $4/9$ and $1/15$. There is no term of exact denominator $12$.

## Proof map

| Mathematical step | Lean source |
|---|---|
| Cyclotomic action and finite matrices | [Cyclotomic](FourRows/Cyclotomic.lean), [Gamma](FourRows/Gamma.lean) |
| Nonzero primitive odd Fourier coefficients and separation of denominators | [Nonvanishing](FourRows/Nonvanishing.lean), [Projection](FourRows/Projection.lean), [Fourier](FourRows/Fourier.lean), [Extract](FourRows/Extract.lean) |
| Local differences on reduction fibres and triangularity under reflection | [Local](FourRows/Local.lean), [Coordinates](FourRows/Coordinates.lean), [Fiber](FourRows/Fiber.lean), [Separation](FourRows/Separation.lean) |
| Independence for the full table and its Gamma values | [Full](FourRows/Full.lean), [PiGamma](FourRows/PiGamma.lean) |
| Period field membership for powers of Gamma and for prime logarithms | [Periods](FourRows/Periods.lean), [Logs](FourRows/Logs.lean), [Dirichlet](FourRows/Dirichlet.lean) |
| Specialization to the numerical Dirichlet series and combination of fields | [PeriodJoin302](PeriodJoin302.lean), [Tower](FourRows/Tower.lean), [Joint](FourRows/Joint.lean) |

The intermediate lemmas in `PeriodJoin302` and `Tower` take hypotheses. The final proof supplies them from the assembled upstream declarations and the local results. Read the types printed in [verification.txt](verification.txt) alongside the proof terms.

The project grew out of [this earlier development](https://github.com/lixiang90/Zeta-Irrationality-Research/tree/c0ff2099d0bcc9695a9a403a27cfa99ce43cd60a/lean304). The local proofs and documentation were developed with AI assistance. The upstream Lean results are due to [OpenAI](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). For related mathematical work see [M. Conrad, Theorem 4.2.3 and Section 4.3](https://perisic.com/marc/PUBL/thesis.pdf#page=99) and [D. Goel, Example 5.3](https://hexagonmath.org/pdf/2612.01638v1#page=17).
