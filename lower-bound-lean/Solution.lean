module

public import Poisson109b.Defs
import Poisson109b.FiniteExpect


@[expose] public section

namespace Poisson109b

open scoped Classical ENNReal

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
    (6390 : ℝ) / 10000 < c :=
  c109b_lower_bound_main μ X hmeas hindep hunif c hlim

end Poisson109b
