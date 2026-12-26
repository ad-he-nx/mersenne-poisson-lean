# Limits of Gillies’ Poisson model for prime factors of Mersenne numbers

Adam Henriksson · Revised 26 December 2026

[Preprint](paper/Mersenne-Prime-Factors.pdf) · [LaTeX](paper/Mersenne-Prime-Factors.tex) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Palomar metadata](formalization.yaml)

For a prime exponent $p$, let $D_p(A,B)$ count the distinct prime divisors of $M_p=2^p-1$ in $[A,B]$. Gillies’ model predicts a Poisson law with mean asymptotic to $\log(\log B/\log\max(A,2p))$.

In both families below, $B^2<M_p<A^3$. Three distinct prime divisors in the interval would have product greater than $M_p$. The total variation bounds hold for any probability weights on each nonempty block.

| Prime exponents | Interval | Poisson parameter | Total variation distance |
|---|---|---|---|
| $31m\leq p\leq32m$ | $[2^{11m},2^{15m}]$ | $\log(15/11)$ | $>1/300$ |
| $72m<p\leq75m$ | $[2^{25m},2^{36m}]$ | $\log(36/25)$ | $>3/500$ |

Both counterexamples are unconditional. The Poisson prediction for actual prime divisors remains open when $\log B=o(p)$ and the mean tends to a finite positive limit.

## Formal results

[Comparator](comparator.json) checks 11 declarations in the `Gillies` namespace. The [statement file](Challenge.lean) imports only Mathlib modules. Each proof hole there corresponds to a target in the comparison. The [solution](Solution.lean) imports the proofs independently.

| Preprint | Lean declaration | Result |
|---|---|---|
| Theorem 1 | [`two_blocks`](Solution.lean#L20) | Both samples grow and satisfy the interval and mean conditions. In each, the probability of exactly three divisors fails to converge to the prediction. |
| Theorem 1, first block | [`first_distance`](Solution.lean#L26) | The total variation distance exceeds 1/300 for arbitrary weights. |
| Theorem 1, second block | [`second_distance`](Solution.lean#L32) | The total variation distance exceeds 3/500 for arbitrary weights. |
| Theorem 1, equation (2) | [`six_errors`](Solution.lean#L38) | After splitting the interval at $2^{30m}$, the largest of the six absolute errors is at least (1 − 5 log(6/5))/162 and exceeds 1/2000. |
| Theorem 1, first block | [`first_no_weak_limit`](Solution.lean#L45) | Weak convergence to the predicted Poisson law fails for every sequence of weights. |
| Theorem 1, second block | [`second_no_weak_limit`](Solution.lean#L56) | The same failure of weak convergence holds for the second family. |
| Theorem 2 | [`mass_separation`](Solution.lean#L67) | Rational abc gives separation by a continuous test for every 0 < β < 1/2, including the model conditioned on total mass at most one. |
| Theorem 2, β = 2/5 | [`mass_at_two_fifths`](Solution.lean#L72) | Under rational abc the explicit test separates the laws for every threshold below 1/2304. |
| Theorem 2, β = 2/5 | [`model_lower_bounds`](Solution.lean#L76) | Both model expectations have lower limit at least 1/2304, unconditionally. |
| Theorem 3 | [`sieve_poisson_limit`](Solution.lean#L82) | Under Dirichlet GRH, the joint law of retained counts in disjoint rescaled intervals converges in total variation to a product of Poisson laws. |
| Proposition 4 | [`maximum_gap`](Solution.lean#L92) | For every positive odd modulus Q the maximum exclusion length equals half the largest gap between reduced residues modulo 2Q, minus one. |

Theorem 3 counts sieve candidates. A surviving value 2kp + 1 can be composite. The comparison uses hypothesis D from Section 5. The proof files also derive the result from hypothesis E on Dedekind zeta functions. The general size, sharpness and relative-mean arguments in Section 3 and the covering estimate in Section 6 are written proofs. The finite computations in Section 7 have separate arithmetic checks.

## Background and proof files

The full-range prediction appears in [Gillies](https://doi.org/10.2307/2003409) and [Wagstaff](https://doi.org/10.1090/S0025-5718-1983-0679454-X). The sampling rule and the distinction between the full range and the small-factor question are set out in Section 1.

[FactorWindows.lean](FactorWindows.lean) contains the two counterexamples, the logarithmic mass test and the sieve argument. [SieveLimit.lean](SieveLimit.lean) supplies the analytic estimates under Dirichlet GRH. It uses the uniform character bound in the [formalization of Lippmann and McGown](https://github.com/google-deepmind/formal-papers-2023/tree/757f8f1280e364a93317eb28f361555e720e9dca/arxiv/2311.17231) and the conditional von Koch theorem in [PaperLib](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/RiemannHypothesis). The [arithmetic programs](verification/README.md) check the numerical inequalities and all eight gap distributions.

[PaperLib](PaperLib) contains the 97 modules needed for the analytic estimates and their proofs. The files are unchanged from [Google DeepMind’s source](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib). Including these modules directly lets Lake build the required part of Tau Ceti without loading the full FormalPapers project.

## Reproducing the checks

The [toolchain](lean-toolchain) selects Lean 4.36.0. The [manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) together with their dependencies. Use Git, Elan, Python 3.10 or later and 64-bit Linux with Bubblewrap.

```sh
lake exe cache get
lake build
lake env lean CheckSubmission.lean
lake env leanchecker -v Solution
lake comparator --config comparator.json
python3 verification/check_mersenne.py
python3 verification/verify.py --check
python3 verification/independent.py
```

[CheckSubmission.lean](CheckSubmission.lean) prints the [compared statements and their axiom dependencies](Statements.txt). The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

In the [original package](https://github.com/ad-he-nx/mersenne-poisson-lean/tree/a23ace916c255ccb4aadf5941a20f989eddf9307), Comparator matched all eleven statements locally. Lean, Con-Ron and NanoDa accepted the solution export. That check used prebuilt exports with nested Bubblewrap sandboxing disabled. The [Palomar preflight](.github/workflows/preflight.yml) runs separately on GitHub Actions for the selected commit.

## Authorship and review

AI tools assisted with research, programming, writing and formalization. GPT-6.2 Astra was the principal AI tool used in developing the proofs. OpenAI Codex (GPT-6) prepared the comparison, checked the theorem statements against the preprint and ran the local tests. The preprint has not undergone peer review.

[Creative Commons Attribution 4.0 International](LICENSE) applies to the original material. The upstream files [Defs.lean](Papers/arxiv_2311_17231/Defs.lean) and [TheoremTwo.lean](Papers/arxiv_2311_17231/TheoremTwo.lean) retain their attribution notices and [Apache 2.0 license](Papers/arxiv_2311_17231/LICENSE). The [PaperLib modules](PaperLib) retain their [Apache 2.0 license](PaperLib/LICENSE). See the [dependency notices](THIRD-PARTY-NOTICES.txt).

## Versions

| Date | Zenodo | Contents |
|---|---|---|
| 8 Dec 2026 | [v1](https://zenodo.org/records/24965077) | The first family of intervals disproves Gillies’ full-range Poisson prediction. The total variation distance exceeds $1/300$. |
| 8 Dec 2026 | [Companion preprint](https://zenodo.org/records/24972724) | The second family gives a total variation distance above $3/500$. At least one of six probability errors exceeds $1/2000$. |
| 10 Dec 2026 | [First Lean proofs](https://zenodo.org/records/25041724) | Both revised preprints with complete Lean proofs of the two counterexamples. |
| 26 Dec 2026 | [v2](https://zenodo.org/records/25649936) | Combined preprint and Lean sources. Theorem 1 now includes both constructions. |
