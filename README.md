# Lower Bound on the Three-Dimensional Random Euclidean Minimum Spanning Tree Constant ($C_{109b}$)

Lean 4.36.0 + Mathlib v4.36.0 formalization proving

$$C_{109b} > \frac{6390}{10000} = 0.6390$$

for the almost-sure limit $C_{109b} = \lim_{n \to \infty} L_n / n^{2/3}$ of the Euclidean minimum spanning tree length $L_n$ of $n$ i.i.d. uniform random points in $[0, 1]^3$ (`teorth/optimizationproblems` constant `109b`).

This improves upon the unstarred lower bound $0.5539$ (`[AB1992]`) on the `teorth/optimizationproblems` `109b` table by $0.0851$. Tighter unrefereed starred lower bounds (`0.6384*` `[Gup2026-3D]` up to `0.643111*` `[Haz2026-109b112b]`) are also listed on `constants/109b.md`.

## Method

- **Kruskal component integral and finite-$n$ domination (`Poisson109b/Kruskal.lean`, `GridBound.lean`, `FiniteExpect.lean`)**: Expresses $L_n / n^{2/3}$ via the Kruskal connected-component integral $\int_0^\infty (\mathrm{compCount}(P, r) - 1)\,dr$ and passes to the limit via `tendsto_integral_mstLen_div` and `le_of_tendsto_of_tendsto` using a uniform pointwise bound `26` (the namespace `Poisson109b` is historical; all bounds use finite-$n$ uniform points).
- **Empty-lune and 4-cycle bypass exclusion on $[0, 43/50]$ (`Poisson109b/BypassBoxes.lean`, `Volumes3D.lean`, `FiniteExpect.lean`)**: Bounds the edge survival density using an empty open lune of volume $(5\pi/12) s^3$ together with four disjoint $90^\circ$-rotational sectors, each packed by 80 exact-rational axis-aligned boxes (per-sector volume $\ge (435950 / 8000000) s^3$, contributing $\approx 1.03 \times 10^{-4}$ above the $\approx 0.638914$ base+iso term).
- **Isolated component counts ($k = 1, 2, 3$) on $[43/50, 103/50]$ (`Poisson109b/RadialCap.lean`, `IsoExpect.lean`)**: Counts isolated vertices, edges, and three-vertex components via exact spherical-cap and two-ball intersection volume formulas.
- **Exact integer quadrature certificate (`Poisson109b/CertCore.lean`, `IsoShard0..3.lean`, `IsoStitch.lean`, `CertSound.lean`)**: Certifies the numerical lower bound $> 6390 / 10000$ in 48-bit fixed-point integer arithmetic inside Lean's kernel.

See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for the module overview and theorem isolation details.

## References

- `[AB1992]` F. Avram and D. Bertsimas, *The minimum spanning tree constant in geometrical probability and under the independent model: a unified approach*, Ann. Appl. Probab. **2** (1992), 113–130. `doi:10.1214/aoap/1177005773`
- `[Gup2026-3D]` M. Gupta, *Bounds for four three-dimensional random Euclidean optimization constants*, unrefereed computer-assisted proofs. <https://github.com/mnn31/random-euclidean-constants-3d/tree/2e47762c13882930a0368b5ee6cde8d1babd4686/mst>
- `[Haz2026-109b112b]` Hazenix project, *Lower bounds for three-dimensional random Euclidean spanning and Steiner trees* (2026). <https://github.com/Hazenix/euclidean-trees-3d/tree/v1.0.0>

## Build

```bash
cd lower-bound-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

## License

MIT. Copyright (c) 2026 G. Du.
