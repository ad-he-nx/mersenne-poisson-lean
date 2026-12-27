# A counterexample to Gillies’ Poisson law for prime factors of Mersenne numbers

Adam Henriksson · Revised 26 December 2026

[Preprint](paper/Gillies.pdf) · [LaTeX](paper/Gillies.tex) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Theorem index](Theorems.md) · [Palomar metadata](formalization.yaml)

For a prime exponent $p$, let $D_p(A,B)$ count the distinct prime divisors of $M_p=2^p-1$ in $[A,B]$. Gillies’ Poisson prediction fails even when $p$ is sampled uniformly from all primes in $(X,2X]$ and the endpoints are common to the entire block.

For all sufficiently large integers $X$, the interval $[2^{X/4},2^{X/2}]$ has predicted mean $\log 2$. Eight distinct prime factors in this interval would have product at least $2^{2X}>M_p$. The observed probability of eight factors is therefore zero, whereas a Poisson variable of mean $\log 2$ assigns it positive probability.

Theorem 1 gives counterexamples for **every prescribed positive mean** below every fixed power cutoff $M_p^\theta$ with $0<\theta\leq 1/2$. In the smaller range $\log B=o(p)$, Theorem 4 gives a different example. Both means tend to zero and the relative error exceeds $0.397$ infinitely often. The case of a finite positive limiting mean in that smaller range remains open.

## Formal results

[Comparator](comparator.json) checks six declarations in the namespace `Gillies`. The [statement file](Challenge.lean) imports only Mathlib. Each statement has a corresponding proof in [Solution.lean](Solution.lean).

| Preprint | Declaration | Conclusion |
|---|---|---|
| Abstract and §2 | `dyadic_window` | The mean is $\log 2$ and the count is at most seven throughout the block. |
| Theorem 1(i) | `common_windows` | One interval excludes a fixed positive Poisson tail for every choice of sampling weights on the block. |
| Theorem 1(ii) | `exponent_windows` | One rule depending on $p$ prevents weak convergence whenever $p$ tends to infinity in probability. |
| Theorem 4 | `relative_error` | The relative error has the positive lower bound in (5) for its limit superior. |
| Theorem 4 with $r=2$ | `dyadic_relative_error` | The relative error exceeds $0.397$ infinitely often. |
| Theorem 4 as $r\downarrow1$ | `bound_limit` | The lower bound tends to one. |

All six conclusions are unconditional. The [theorem index](Theorems.md) covers the other results and their hypotheses across all thirteen sections. The Palomar comparison is limited to the six statements above.

## Verification

The [v3 library](Gillies.lean) uses Lean 4.36.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Run the following commands from the repository root with Git, elan and Bubblewrap installed.

~~~bash
lake exe cache get
lake build
lake env lean CheckSubmission.lean
lake comparator --config comparator.json
~~~

[CheckSubmission.lean](CheckSubmission.lean) prints the [six statements and their axiom dependencies](Statements.txt). The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [Palomar preflight](.github/workflows/preflight.yml) runs separately for each selected commit.

## Authorship and review

AI tools assisted with research, formalization, programming and writing. GPT-6.3 Astra made the main AI contribution to the proof. OpenAI Codex (GPT-6) prepared the Palomar comparison. The preprint has not undergone peer review.

[Creative Commons Attribution 4.0 International](LICENSE) applies to the original material.

## Versions

| Date | Zenodo | Contents |
|---|---|---|
| 8 Dec 2026 | [v1](https://zenodo.org/records/24965077) | First family of counterexamples. |
| 8 Dec 2026 | [Companion preprint](https://zenodo.org/records/24972724) | Second family and the split into two subintervals. |
| 10 Dec 2026 | [First Lean proofs](https://zenodo.org/records/25041724) | Both constructions with Lean proofs. |
| 26 Dec 2026 | [v2](https://zenodo.org/records/25649936) | Combined preprint and formalization. |
| 26 Dec 2026 | [v3](https://zenodo.org/records/25670110) | Every positive mean and the relative error at vanishing mean. |
