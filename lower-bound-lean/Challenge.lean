module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Three-Dimensional Random Euclidean Minimum Spanning Tree Constant (`C_109b`) — Challenge

Canonical Comparator challenge statement for problem `109b` in `teorth/optimizationproblems`:
for i.i.d. uniform random points `X_1, ..., X_n` in `[0, 1]^3`, any almost-sure limit `c` of
`mstLen (X_1, ..., X_n) / n^(2/3)` satisfies `6390 / 10000 < c`.
-/

@[expose] public section

namespace Poisson109b

open scoped Classical ENNReal

/-- Ambient three-dimensional Euclidean space `ℝ³`. -/
abbrev Point3 := EuclideanSpace ℝ (Fin 3)

/-- The unit cube `[0, 1]³ ⊂ ℝ³`. -/
def unitCube3 : Set Point3 :=
  {x | ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Total Euclidean edge length of a finite graph `T` on `Fin m` embedded by `Z : Fin m → ℝ³`.
Each undirected edge `{u, v}` is counted twice in the ordered sum, hence the factor `1 / 2`. -/
noncomputable def treeLength {m : ℕ} (T : SimpleGraph (Fin m)) (Z : Fin m → Point3) : ℝ :=
  ((1 : ℝ) / ((1 : ℝ) + (1 : ℝ))) *
    ∑ u : Fin m, ∑ v : Fin m, if T.Adj u v then dist (Z u) (Z v) else 0

/-- Minimum spanning tree length `L_n(P)` of a finite point configuration `P : Fin n → ℝ³`. -/
noncomputable def mstLen {n : ℕ} (P : Fin n → Point3) : ℝ :=
  sInf { L : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ treeLength T P = L }

/-- Strict lower bound `6390 / 10000 < C_109b` on the three-dimensional random Euclidean
minimum spanning tree constant (`teorth/optimizationproblems`, constant `109b`). -/
theorem lower_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (X : ℕ → Ω → Point3)
    (hmeas : ∀ k, Measurable (X k))
    (hindep : ProbabilityTheory.iIndepFun X μ)
    (hunif : ∀ k, MeasureTheory.Measure.map (X k) μ =
      MeasureTheory.volume.restrict unitCube3)
    (c : ℝ)
    (hlim : ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n : ℕ => mstLen (fun i : Fin n => X i.1 ω) / (n : ℝ) ^ (2 / 3 : ℝ))
      Filter.atTop (nhds c)) :
    (6390 : ℝ) / 10000 < c := by
  sorry

end Poisson109b
