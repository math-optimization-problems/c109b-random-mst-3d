module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic


@[expose] public section

namespace Poisson109b

open scoped Classical ENNReal

abbrev Point3 := EuclideanSpace ℝ (Fin 3)

def unitCube3 : Set Point3 :=
  {x | ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1}

noncomputable def treeLength {m : ℕ} (T : SimpleGraph (Fin m)) (Z : Fin m → Point3) : ℝ :=
  ((1 : ℝ) / ((1 : ℝ) + (1 : ℝ))) *
    ∑ u : Fin m, ∑ v : Fin m, if T.Adj u v then dist (Z u) (Z v) else 0

noncomputable def mstLen {n : ℕ} (P : Fin n → Point3) : ℝ :=
  sInf { L : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ treeLength T P = L }

end Poisson109b
