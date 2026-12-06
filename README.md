# mathoverflow-424869

Lean 4 and Mathlib formalization resolving [MathOverflow question 424869](https://mathoverflow.net/questions/424869) (*What about Hopf algebra and fusion structures for intertwiner algebras?*, posed by Jeanne Scott on June 16, 2022) on Hopf algebra, Bohm-Nill-Szlachanyi weak Hopf algebra, dimension-preserving fusion ring, and orthogonal Verlinde character table structures for mixed general-linear, blob, and Temperley-Lieb intertwiner algebras.

## Summary

Over any field `k` of characteristic zero (and over any field `k` for simple-unit weak Hopf rigidity), we classify Hopf, weak Hopf, fusion, and Verlinde structures across the classical intertwiner subalgebras of `Module.End`:

- **Okada's fifth algebra and mixed `GL(V)`-intertwiners** (`okadaFifth_hopf_and_wedderburn`, `okadaFifth_not_groupAlgebra`, `mixedIntertwiner_hopf_and_group_dichotomy`): for `dim_k V >= 5`, Okada's fifth algebra `End_{GL(V)}(V^{tensor 4} tensor V*)` (`OkadaFifthAlgebra k V`, dimension `120`, Wedderburn block sizes `[1, 1, 2, 3, 3, 4, 4, 8]`) admits an involutive non-commutative, non-cocommutative Hopf algebra structure via the Kac-Takeuchi bicrossed product `k^{C_5} bowtie k[S_4]` of `S_5 = C_5 S_4`, yet is not `k`-algebra isomorphic to `k[G]` for any group `G`. For every `2 <= n <= dim_k V`, `End_{GL(V)}(V^{tensor (n-1)} tensor V*)` (`MixedIntertwinerAlgebra k V (n - 1)`, dimension `n!`) carries an involutive Hopf structure (non-cocommutative for `n >= 4`), is isomorphic to `k[S_n]` for `n <= 4`, and forces any group `G` realizing it for `n >= 6` to be finite non-solvable of order `n!` with `|G / [G, G]| = 2`.
- **Blob and Temperley-Lieb dichotomies and Hopf character divisibility** (`blobAlgebra_wedderburn_and_fusion_iff`, `blobAlgebra_admitsHopf_iff`, `temperleyLieb_wedderburn_fusion_and_hopf_iff`, `multimatrix_character_count_dvd_finrank`): for `dim_k V = 2`, `BlobAlgebra k V n = End_{SL(V)}(V^{tensor n} tensor Sym^n(V))` (dimension `C(2n, n)`, blocks `C(n, j)`) admits a dimension-preserving fusion ring iff `n in {0, 1, 2, 4}` (with exactly three unit-fixed fusion rings at `n = 4`) yet admits a Hopf structure iff `n <= 2`; `TemperleyLiebAlgebra k V n = End_{SL(V)}(V^{tensor n})` (Catalan dimension `C_n`, ballot blocks) admits either structure iff `n <= 2`; and on any characteristic-zero multimatrix Hopf algebra, the count of one-dimensional blocks divides the total dimension.
- **Simple-unit weak Hopf algebra rigidity** (`simpleUnit_weakHopf_rigidity`, `intertwiner_weakHopf_classification`): over any field `k`, every Bohm-Nill-Szlachanyi weak Hopf algebra with simple unit and a one-dimensional character reduces to an ordinary Hopf algebra; every `TL_k(n)` and `Blob_k(n)` admits an involutive pair-groupoid weak Hopf structure for all `n >= 0`, whereas simple-unit weak Hopf structures exist iff `n <= 2` (and for all `2 <= n <= dim_k V` on `MixedIntertwinerAlgebra`).
- **Orthogonal Verlinde character tables** (`okadaFifth_integer_verlinde_table`, `verlinde_chebyshev_classical_and_unweighted_iff`): explicit `8 x 8` integer self-dual Verlinde table for Okada's fifth algebra with formal codegrees `[120, 30, 12, 8, 6, 6, 6, 4]`, truncated `SU(2)_m` Chebyshev Verlinde tables for all `m >= 0`, sharp ballot (`n <= 2`) and binomial (`n in {0, 1, 2, 4}`) classical Verlinde classification including real `Q(sqrt 2)` and integer-codegree `[70, 2, 5, 7, 7]` Hermitian `Q(sqrt(-7))` tables for `Blob_k(4)`, and self-dual unweighted row orthogonality iff `r = 2^a`.

All 11 exported theorems in `Mathoverflow424869.lean` contain no `sorry`, `decide`, `native_decide`, or custom axioms and depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Repository Layout

- `Mathoverflow424869.lean` -- self-contained Lean 4 development (22 definitions and structures, 11 exported theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement/solution interface for [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_424869.tex`, `paper/mathoverflow_424869.pdf` -- companion AMS LaTeX paper (22 pages).
- `formalization.yaml` -- [Palomar Registry](https://submit.palomar-registry.org/) `v0.4` metadata.

## Build and Verification

```sh
lake exe cache get
lake build
./scripts/check-lean-sources.py Mathoverflow424869.lean Challenge.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind). Released under the Apache License 2.0 (`LICENSE`).
