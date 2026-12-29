# Three-Dimensional Random Euclidean MST Constant (`C_109b`) — Lower Bound Package

Lean 4.36.0 + Mathlib v4.36.0 proof of `Poisson109b.lower_bound`:

$$C_{109b} > \frac{6390}{10000}.$$

- `Challenge.lean`: standalone statement (zero local imports, one Comparator placeholder `sorry`).
- `Solution.lean`: proves `Poisson109b.lower_bound` with zero `sorry`.
- `Poisson109b/Defs.lean`: `Point3`, `unitCube3`, `treeLength`, and `mstLen`.
- `Poisson109b/Kruskal.lean`, `GridBound.lean`: Kruskal component identity, edge-exclusion / isolated-component lower bounds, and deterministic $O(n^{2/3})$ grid spanning-tree bound.
- `Poisson109b/Volumes3D.lean`, `RadialCap.lean`, `BypassBoxes.lean`: exact 3D ball/lune/cap volumes and 80-box rational sector packing.
- `Poisson109b/CertCore.lean`, `IsoShard0..3.lean`, `IsoStitch.lean`, `CertSound.lean`: zero-Mathlib integer fixed-point quadrature certificate and Mathlib soundness bridge.
- `Poisson109b/IsoExpect.lean`, `FiniteExpect.lean`: finite-$n$ expectation bounds, dominated convergence (`tendsto_integral_mstLen_div`), and `le_of_tendsto_of_tendsto` assembly.

## Build

```bash
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

## License

MIT. Copyright (c) 2026 G. Du.
