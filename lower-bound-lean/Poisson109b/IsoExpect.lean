module

public import Poisson109b.Defs
public import Poisson109b.Kruskal
public import Poisson109b.Volumes3D
public import Poisson109b.BypassBoxes
public import Poisson109b.CertSound
public import Poisson109b.RadialCap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace Poisson109b

open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology


noncomputable def unifCube3 : Measure Point3 :=
  volume.restrict unitCube3

instance : IsProbabilityMeasure unifCube3 := by
  constructor
  unfold unifCube3
  rw [Measure.restrict_apply_univ, volume_unitCube3]

noncomputable def piCube3 (m : ℕ) : Measure (Fin m → Point3) :=
  Measure.pi fun _ : Fin m => unifCube3

instance (m : ℕ) : IsProbabilityMeasure (piCube3 m) := by
  unfold piCube3; infer_instance

lemma piCube3_empty_prob {m : ℕ} {S : Set Point3} (hS : MeasurableSet S) :
    (piCube3 m) {P : Fin m → Point3 | ∀ k : Fin m, P k ∉ S} =
      ENNReal.ofReal ((1 - (volume (S ∩ unitCube3)).toReal) ^ m) := by
  have hset : {P : Fin m → Point3 | ∀ k : Fin m, P k ∉ S} = Set.univ.pi (fun _ : Fin m => Sᶜ) := by
    ext P; simp
  rw [hset, piCube3, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hv_le : volume (S ∩ unitCube3) ≤ 1 :=
    le_trans (measure_mono Set.inter_subset_right) volume_unitCube3.le
  have hv_ne_top : volume (S ∩ unitCube3) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hv_le
  have hcomp : unifCube3 Sᶜ = ENNReal.ofReal (1 - (volume (S ∩ unitCube3)).toReal) := by
    have h1 : unifCube3 Sᶜ = 1 - unifCube3 S := by
      have htot := measure_compl hS (measure_ne_top unifCube3 S)
      rwa [measure_univ] at htot
    rw [h1, unifCube3, Measure.restrict_apply hS,
        ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hv_ne_top]
  rw [hcomp, ENNReal.ofReal_pow (by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hv_le
    simp only [ENNReal.toReal_one] at this; linarith)]

lemma integral_empty_ind {m : ℕ} {S : Set Point3} (hS : MeasurableSet S) :
    (∫ P : Fin m → Point3, (if ∀ k : Fin m, P k ∉ S then (1 : ℝ) else 0) ∂piCube3 m) =
      (1 - (volume (S ∩ unitCube3)).toReal) ^ m := by
  have hset_meas : MeasurableSet {P : Fin m → Point3 | ∀ k : Fin m, P k ∉ S} := by
    have : {P : Fin m → Point3 | ∀ k : Fin m, P k ∉ S} = Set.univ.pi (fun _ : Fin m => Sᶜ) := by
      ext P; simp
    rw [this]; exact MeasurableSet.univ_pi fun _ => hS.compl
  have hind : (fun P : Fin m → Point3 => if ∀ k : Fin m, P k ∉ S then (1 : ℝ) else 0) =
      Set.indicator {P : Fin m → Point3 | ∀ k : Fin m, P k ∉ S} (fun _ => (1 : ℝ)) := by
    ext P; simp [Set.indicator]
  rw [hind, MeasureTheory.integral_indicator hset_meas, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, piCube3_empty_prob hS]
  have hv_le : volume (S ∩ unitCube3) ≤ 1 := le_trans (measure_mono Set.inter_subset_right) volume_unitCube3.le
  have hto : (volume (S ∩ unitCube3)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hv_le
  exact ENNReal.toReal_ofReal (pow_nonneg (by linarith) m)

lemma integral_iid_eq_piCube3
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Point3)
    (hmeas : ∀ k, Measurable (X k))
    (hindep : ProbabilityTheory.iIndepFun X μ)
    (hunif : ∀ k, Measure.map (X k) μ = volume.restrict unitCube3)
    (n : ℕ) {F : (Fin n → Point3) → ℝ} (hF : StronglyMeasurable F) :
    (∫ ω, F (fun i : Fin n => X i.1 ω) ∂μ) = ∫ P, F P ∂piCube3 n := by
  have hind_fin : ProbabilityTheory.iIndepFun (fun i : Fin n => X i.1) μ :=
    hindep.precomp Fin.val_injective
  have hmap : Measure.map (fun ω (i : Fin n) => X i.1 ω) μ = piCube3 n := by
    have h1 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n => (hmeas i.1).aemeasurable)).mp hind_fin
    rw [h1]
    unfold piCube3 unifCube3
    congr 1; funext i; exact hunif i.1
  rw [← hmap, MeasureTheory.integral_map_of_stronglyMeasurable
    (measurable_pi_iff.mpr fun i => hmeas i.1) hF]

lemma integral_piCube3_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : (Fin n → Point3) → ℝ) :
    (∫ P, F (fun i => P (σ i)) ∂piCube3 n) = ∫ P, F P ∂piCube3 n := by
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Point3) σ.symm)
      (piCube3 n) (piCube3 n) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => unifCube3) σ.symm
  have h1 := MeasureTheory.integral_map_equiv (μ := piCube3 n)
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Point3) σ.symm) F
  rw [hmp.map_eq] at h1
  rw [h1]
  congr 1; funext P; congr 1; funext i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, σ.symm_symm]

lemma integral_piCube3_succ {m : ℕ} {F : (Fin (m + 1) → Point3) → ℝ}
    (hF : Integrable F (piCube3 (m + 1))) :
    (∫ P, F P ∂piCube3 (m + 1)) =
      ∫ u, (∫ rest, F (Fin.cons u rest) ∂piCube3 m) ∂unifCube3 := by
  let e : (Fin (m + 1) → Point3) ≃ᵐ Point3 × (Fin m → Point3) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Point3) 0
  have hmp : MeasurePreserving e (piCube3 (m + 1)) (unifCube3.prod (piCube3 m)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unifCube3) 0
  have he_symm : ∀ p : Point3 × (Fin m → Point3), e.symm p = Fin.cons p.1 p.2 := by
    intro p; funext i
    refine Fin.cases ?_ ?_ i
    · simp [e]
    · intro j; simp [e]
  have hmp_symm : MeasurePreserving e.symm (unifCube3.prod (piCube3 m)) (piCube3 (m + 1)) := hmp.symm
  have h1 := MeasureTheory.integral_map_equiv (μ := unifCube3.prod (piCube3 m)) e.symm F
  rw [hmp_symm.map_eq] at h1
  rw [h1]
  have hint_prod : Integrable (fun p : Point3 × (Fin m → Point3) => F (e.symm p)) (unifCube3.prod (piCube3 m)) :=
    (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  rw [MeasureTheory.integral_prod _ hint_prod]
  simp_rw [he_symm]

lemma piCongrLeft_symm_apply {n m : ℕ} (e : Fin n ≃ Fin m) (Q : Fin m → Point3) (idx : Fin n) :
    MeasurableEquiv.piCongrLeft (fun _ => Point3) e.symm Q idx = Q (e idx) := by
  change (Equiv.piCongrLeft (fun _ => Point3) e.symm) Q idx = Q (e idx)
  have h := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin n => Point3) e.symm Q (e idx)
  simpa using h

lemma measurable_fin_cons {m : ℕ} (u : Point3) :
    Measurable (fun rest : Fin m → Point3 => (Fin.cons u rest : Fin (m + 1) → Point3)) :=
  measurable_pi_iff.mpr fun k => by
    refine Fin.cases ?_ ?_ k
    · exact measurable_const
    · intro j; exact measurable_pi_apply j

lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s')).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' has ih =>
    simp_rw [Finset.sum_insert has]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s'))
          (integrable_finset_sum_fun s' fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma integrable_piCube3_succ {m : ℕ} {F : (Fin (m + 1) → Point3) → ℝ}
    (hF : Integrable F (piCube3 (m + 1))) :
    Integrable (fun u : Point3 => ∫ rest, F (Fin.cons u rest) ∂piCube3 m) unifCube3 := by
  let e : (Fin (m + 1) → Point3) ≃ᵐ Point3 × (Fin m → Point3) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Point3) 0
  have hmp : MeasurePreserving e.symm (unifCube3.prod (piCube3 m)) (piCube3 (m + 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unifCube3) 0).symm
  have hp : Integrable (Function.uncurry fun u (rest : Fin m → Point3) => F (Fin.cons u rest))
      (unifCube3.prod (piCube3 m)) := by
    have heq : (Function.uncurry fun u (rest : Fin m → Point3) => F (Fin.cons u rest)) =
        fun p => F (e.symm p) := by
      funext ⟨u, rest⟩; dsimp only [Function.uncurry]; congr 1; funext i
      refine Fin.cases ?_ ?_ i
      · simp [e]
      · intro j; simp [e]
    rw [heq]; exact (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  exact hp.integral_prod_left

lemma measurable_compCount_div {n : ℕ} (α : ℝ) :
    Measurable (fun q : (Fin n → Point3) × ℝ => ((compCount q.1 (q.2 / α) : ℝ) - 1) / (n : ℝ)) := by
  have hfin : ∀ G : SimpleGraph (Fin n),
      MeasurableSet {q : (Fin n → Point3) × ℝ | geoGraph q.1 (q.2 / α) = G} := by
    intro G
    have : {q : (Fin n → Point3) × ℝ | geoGraph q.1 (q.2 / α) = G} =
        ⋂ u : Fin n, ⋂ v : Fin n,
          if G.Adj u v then {q | u ≠ v ∧ dist (q.1 u) (q.1 v) ≤ q.2 / α}
          else {q | ¬ (u ≠ v ∧ dist (q.1 u) (q.1 v) ≤ q.2 / α)} := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_iInter, SimpleGraph.ext_iff, funext_iff, eq_iff_iff]
      refine forall_congr' fun u => forall_congr' fun v => ?_
      by_cases hG : G.Adj u v <;> simp [hG, geoGraph]
    rw [this]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => by
      have h1 : MeasurableSet {q : (Fin n → Point3) × ℝ | u ≠ v ∧ dist (q.1 u) (q.1 v) ≤ q.2 / α} := by
        by_cases huv : u = v
        · have : {q : (Fin n → Point3) × ℝ | u ≠ v ∧ dist (q.1 u) (q.1 v) ≤ q.2 / α} = ∅ := by
            ext q; simp [huv]
          rw [this]; exact MeasurableSet.empty
        · have : {q : (Fin n → Point3) × ℝ | u ≠ v ∧ dist (q.1 u) (q.1 v) ≤ q.2 / α} =
              {q | dist (q.1 u) (q.1 v) ≤ q.2 / α} := by ext q; simp [huv]
          rw [this]
          exact measurableSet_le (((continuous_apply u).comp continuous_fst).dist
            ((continuous_apply v).comp continuous_fst)).measurable (continuous_snd.div_const α).measurable
      split_ifs
      · exact h1
      · exact h1.compl
  have heq_sum : (fun q : (Fin n → Point3) × ℝ => ((compCount q.1 (q.2 / α) : ℝ) - 1) / (n : ℝ)) =
      fun q => ∑ G : SimpleGraph (Fin n),
        if geoGraph q.1 (q.2 / α) = G then ((Fintype.card G.ConnectedComponent : ℝ) - 1) / (n : ℝ) else 0 := by
    ext q
    rw [Finset.sum_eq_single (geoGraph q.1 (q.2 / α))]
    · simp [compCount]
    · intro G _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq_sum]
  exact Finset.measurable_sum _ fun G _ => Measurable.ite (hfin G) measurable_const measurable_const

lemma integrable_compCount_interval {n : ℕ} (hn : 1 ≤ n) {α a b : ℝ} (hab : a ≤ b) :
    Integrable (fun P : Fin n → Point3 =>
      ∫ t in a..b, ((compCount P (t / α) : ℝ) - 1) / (n : ℝ)) (piCube3 n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hmeas_cc := measurable_compCount_div (n := n) α
  refine Integrable.mono' (integrable_const (b - a)) ?_ ?_
  · have hsm : StronglyMeasurable (Function.uncurry fun (P : Fin n → Point3) (t : ℝ) =>
        ((compCount P (t / α) : ℝ) - 1) / (n : ℝ)) := hmeas_cc.stronglyMeasurable
    have hsm_int := StronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioc a b)) hsm
    simpa [intervalIntegral.integral_of_le hab] using hsm_int.aestronglyMeasurable
  · filter_upwards with P
    rw [intervalIntegral.integral_of_le hab]
    have hbd : ∀ t ∈ Set.Ioc a b, ‖((compCount P (t / α) : ℝ) - 1) / (n : ℝ)‖ ≤ 1 := by
      intro t _
      have hcc_ge1 : 1 ≤ compCount P (t / α) := by
        have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        exact Fintype.card_pos_iff.mpr ⟨(geoGraph P (t / α)).connectedComponentMk ⟨0, by omega⟩⟩
      have hcc_le_n : compCount P (t / α) ≤ n := by
        unfold compCount
        have hsurj : Function.Surjective (geoGraph P (t / α)).connectedComponentMk :=
          fun C => C.exists_rep
        simpa [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj
      have h1 : (1 : ℝ) ≤ (compCount P (t / α) : ℝ) := by exact_mod_cast hcc_ge1
      have h2 : (compCount P (t / α) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcc_le_n
      rw [Real.norm_of_nonneg (div_nonneg (by linarith) hn_pos.le), div_le_one hn_pos]
      linarith
    have hint_norm : IntegrableOn (fun t : ℝ => ‖((compCount P (t / α) : ℝ) - 1) / (n : ℝ)‖) (Set.Ioc a b) volume :=
      Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
        (hmeas_cc.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd t ht)
    calc ‖∫ t in Set.Ioc a b, ((compCount P (t / α) : ℝ) - 1) / (n : ℝ)‖
        ≤ ∫ t in Set.Ioc a b, ‖((compCount P (t / α) : ℝ) - 1) / (n : ℝ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioc a b, (1 : ℝ) := MeasureTheory.setIntegral_mono_on
          hint_norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc hbd
      _ = b - a := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]


theorem V2_monoOn : MonotoneOn V2 (Set.Icc (0 : ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · unfold V2; fun_prop
  · unfold V2; intro x _
    exact ((((hasDerivAt_const x (4 / 3 : ℝ)).add (hasDerivAt_id x)).sub
      ((hasDerivAt_pow 3 x).div_const 12)).const_mul Real.pi).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt V2 (Real.pi * (1 - x ^ 2 / 4)) x := by
      unfold V2
      have h := (((hasDerivAt_const x (4 / 3 : ℝ)).add (hasDerivAt_id x)).sub
        ((hasDerivAt_pow 3 x).div_const 12)).const_mul Real.pi
      exact h.congr_deriv (by ring)
    rw [hd.deriv]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    nlinarith [Real.pi_pos]

private lemma exists_perm_map3 {n : ℕ} (hn : 3 ≤ n) (i j l : Fin n)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ σ : Equiv.Perm (Fin n),
      σ ⟨0, by omega⟩ = i ∧ σ ⟨1, by omega⟩ = j ∧ σ ⟨2, by omega⟩ = l := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  set i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
  let σ1 := Equiv.swap i0 i
  let σ2 := σ1.trans (Equiv.swap (σ1 i1) j)
  have hσ2_0 : σ2 i0 = i := by
    dsimp only [σ2, σ1]
    have hne : i ≠ Equiv.swap i0 i i1 := by
      intro he; have := congrArg (Equiv.swap i0 i) he; simp at this; exact h01 this
    simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne hij]
  have hσ2_1 : σ2 i1 = j := by dsimp only [σ2, σ1]; simp [Equiv.swap_apply_left]
  let σ := σ2.trans (Equiv.swap (σ2 i2) l)
  refine ⟨σ, ?_, ?_, ?_⟩
  · dsimp only [σ]; rw [Equiv.trans_apply, hσ2_0]
    have hne : i ≠ σ2 i2 := by rw [← hσ2_0]; exact fun h => h02 (σ2.injective h)
    exact Equiv.swap_apply_of_ne_of_ne hne hil
  · dsimp only [σ]; rw [Equiv.trans_apply, hσ2_1]
    have hne : j ≠ σ2 i2 := by rw [← hσ2_1]; exact fun h => h12 (σ2.injective h)
    exact Equiv.swap_apply_of_ne_of_ne hne hjl
  · dsimp only [σ]; simp [Equiv.swap_apply_left]


private noncomputable def isoInd1 {n : ℕ} (r : ℝ) (P : Fin n → Point3) (i : Fin n) : ℝ :=
  if ∀ k : Fin n, k ≠ i → r < dist (P i) (P k) then 1 else 0

private noncomputable def isoInd2 {n : ℕ} (r : ℝ) (P : Fin n → Point3) (i j : Fin n) : ℝ :=
  if i ≠ j ∧ dist (P i) (P j) ≤ r ∧
     (∀ k : Fin n, k ≠ i → k ≠ j → r < dist (P i) (P k) ∧ r < dist (P j) (P k))
  then 1 else 0

private noncomputable def isoInd3 {n : ℕ} (r : ℝ) (P : Fin n → Point3) (i j l : Fin n) : ℝ :=
  if i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ dist (P i) (P j) ≤ r ∧ dist (P i) (P l) ≤ r ∧
     (∀ m : Fin n, m ≠ i → m ≠ j → m ≠ l →
       r < dist (P i) (P m) ∧ r < dist (P j) (P m) ∧ r < dist (P l) (P m))
  then (if dist (P j) (P l) ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) else 0

private noncomputable def isoK3F3 (n : ℕ) (t : ℝ) (i j : ℕ) : ℝ :=
  ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((j + 1) ^ 3 - j ^ 3 : ℕ) : ℝ) / (9 * (N3 : ℝ) ^ 6)) *
    k3FacReal i j *
    (1 - (V2 (((i + 1 : ℕ) : ℝ) / (N3 : ℝ)) + V2 (((j + 1 : ℕ) : ℝ) / (N3 : ℝ)) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3)

private theorem iso_k3_tri_eq_sq (n : ℕ) (t : ℝ) :
    (∑ i ∈ Finset.range N3, ∑ d ∈ Finset.range (N3 - i),
      let j := i + d
      let sym : ℝ := if i = j then 1 else 2
      let w12 : ℝ := sym * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((j + 1) ^ 3 - j ^ 3 : ℕ) : ℝ)) /
        (9 * (N3 : ℝ) ^ 6)
      w12 * k3FacReal i j *
        (1 - (V2 (((i + 1 : ℕ) : ℝ) / (N3 : ℝ)) + V2 (((j + 1 : ℕ) : ℝ) / (N3 : ℝ)) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3)) =
    ∑ i ∈ Finset.range N3, ∑ j ∈ Finset.range N3, isoK3F3 n t i j := by
  have hF3_sym : ∀ i j : ℕ, (isoK3F3 n t) i j = (isoK3F3 n t) j i := by
    intro i j; unfold isoK3F3
    have hk3_sym : k3FacReal i j = k3FacReal j i := by
      unfold k3FacReal
      have h1 : (i = 0 ∨ j = 0) ↔ (j = 0 ∨ i = 0) := or_comm
      have h2 : i * i + j * j = j * j + i * i := add_comm _ _
      by_cases h0 : i = 0 ∨ j = 0
      · simp [h0, h1.mp h0]
      · have h0' : ¬ (j = 0 ∨ i = 0) := fun h => h0 (h1.mpr h)
        simp only [h0, h0', ↓reduceIte, h2]
        split_ifs <;> ring_nf
    rw [hk3_sym]; ring
  have htri_eq_sq : (∑ i ∈ Finset.range N3, ∑ d ∈ Finset.range (N3 - i),
      (if i = i + d then (1 : ℝ) else 2) * (isoK3F3 n t) i (i + d)) =
      ∑ i ∈ Finset.range N3, ∑ j ∈ Finset.range N3, (isoK3F3 n t) i j := by
    have h1 : ∀ i < N3, (∑ d ∈ Finset.range (N3 - i), (if i = i + d then (1 : ℝ) else 2) * (isoK3F3 n t) i (i + d)) =
        ∑ j ∈ (Finset.range N3).filter (fun j => i ≤ j), (if i = j then (1 : ℝ) else 2) * (isoK3F3 n t) i j := by
      intro i hi
      refine Finset.sum_bij (fun d _ => i + d) ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
      · intro d1 _ d2 _ h; omega
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
        exact ⟨j - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [Finset.sum_congr rfl fun i hi => h1 i (Finset.mem_range.mp hi)]
    have hsplit : (∑ i ∈ Finset.range N3, ∑ j ∈ Finset.range N3, (isoK3F3 n t) i j) =
        (∑ i ∈ Finset.range N3, ∑ j ∈ (Finset.range N3).filter (fun j => i = j), (isoK3F3 n t) i j) +
        (∑ i ∈ Finset.range N3, ∑ j ∈ (Finset.range N3).filter (fun j => i < j), (isoK3F3 n t) i j) +
        (∑ i ∈ Finset.range N3, ∑ j ∈ (Finset.range N3).filter (fun j => j < i), (isoK3F3 n t) i j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hunion : Finset.range N3 =
          ((Finset.range N3).filter (fun j => i = j) ∪ (Finset.range N3).filter (fun j => i < j)) ∪
          (Finset.range N3).filter (fun j => j < i) := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro hj; rcases lt_trichotomy i j with hlt | heq | hgt
          · exact Or.inl (Or.inr ⟨hj, hlt⟩)
          · exact Or.inl (Or.inl ⟨hj, heq⟩)
          · exact Or.inr ⟨hj, hgt⟩
        · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
      have hdj1 : Disjoint ((Finset.range N3).filter (fun j => i = j)) ((Finset.range N3).filter (fun j => i < j)) :=
        Finset.disjoint_filter.mpr fun j _ h1 h2 => by omega
      have hdj2 : Disjoint ((Finset.range N3).filter (fun j => i = j) ∪ (Finset.range N3).filter (fun j => i < j))
          ((Finset.range N3).filter (fun j => j < i)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with h | h <;> omega
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdj2, Finset.sum_union hdj1]
    have hswap : (∑ i ∈ Finset.range N3, ∑ j ∈ (Finset.range N3).filter (fun j => j < i), (isoK3F3 n t) i j) =
        ∑ i ∈ Finset.range N3, ∑ j ∈ (Finset.range N3).filter (fun j => i < j), (isoK3F3 n t) i j := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hF3_sym j i]
    rw [hsplit, hswap]
    have hcomb : (∑ i ∈ Finset.range N3, ∑ j ∈ (Finset.range N3).filter (fun j => i ≤ j),
        (if i = j then (1 : ℝ) else 2) * (isoK3F3 n t) i j) =
        (∑ i ∈ Finset.range N3, ∑ j ∈ (Finset.range N3).filter (fun j => i = j), (isoK3F3 n t) i j) +
        2 * (∑ i ∈ Finset.range N3, ∑ j ∈ (Finset.range N3).filter (fun j => i < j), (isoK3F3 n t) i j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hun : (Finset.range N3).filter (fun j => i ≤ j) =
          (Finset.range N3).filter (fun j => i = j) ∪ (Finset.range N3).filter (fun j => i < j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_union]; constructor
        · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact Or.inl ⟨h1, rfl⟩
          · exact Or.inr ⟨h1, hlt⟩
        · rintro (⟨h1, rfl⟩ | ⟨h1, hlt⟩)
          · exact ⟨h1, le_rfl⟩
          · exact ⟨h1, le_of_lt hlt⟩
      rw [hun, Finset.sum_union (Finset.disjoint_filter.mpr fun j _ h1 h2 => by omega), Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      · refine Finset.sum_congr rfl fun j hj => by
          have hne : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
          simp [hne]
    rw [hcomb]; ring
  have hrw_goal : (∑ i ∈ Finset.range N3, ∑ d ∈ Finset.range (N3 - i),
      let j := i + d
      let sym : ℝ := if i = j then 1 else 2
      let w12 : ℝ := sym * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((j + 1) ^ 3 - j ^ 3 : ℕ) : ℝ)) /
        (9 * (N3 : ℝ) ^ 6)
      w12 * k3FacReal i j *
        (1 - (V2 (((i + 1 : ℕ) : ℝ) / (N3 : ℝ)) + V2 (((j + 1 : ℕ) : ℝ) / (N3 : ℝ)) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3)) =
      ∑ i ∈ Finset.range N3, ∑ j ∈ Finset.range N3, (isoK3F3 n t) i j := by
    rw [← htri_eq_sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
    unfold isoK3F3; ring
  exact hrw_goal

private theorem iso_k1_expect_ge {n : ℕ} (hn : 150 ≤ n) {t : ℝ}
    (ht0 : (43 : ℝ) / 50 ≤ t) (ht1 : t ≤ (103 : ℝ) / 50)
    (hint_I1 : ∀ i : Fin n, Integrable (fun P => isoInd1 (t / (n : ℝ) ^ (1 / 3 : ℝ)) P i) (piCube3 n)) :
    (1 - V1 * t ^ 3 / (n : ℝ)) ^ (n - 1) ≤
      ∫ P, isoInd1 (t / (n : ℝ) ^ (1 / 3 : ℝ)) P ⟨0, by omega⟩ ∂piCube3 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set α : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hn_pos _
  have hα3 : α ^ 3 = (n : ℝ) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  set r : ℝ := t / α
  have hr_pos : 0 < r := div_pos (by linarith) hα_pos
  have hr3 : r ^ 3 = t ^ 3 / (n : ℝ) := by dsimp only [r]; rw [div_pow, hα3]
  have hr_le : 2 * r ≤ 1 := by
    have hα_ge : (5 : ℝ) ≤ α := by
      have h125 : (125 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 125 ≤ n)
      have hpow : (5 : ℝ) ^ 3 ≤ α ^ 3 := by linarith [hα3]
      nlinarith [sq_nonneg (α - 5)]
    dsimp only [r]; rw [mul_div_assoc', div_le_iff₀ hα_pos]; linarith
  have hV2_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, V2 s ≤ 9 := by
    intro s hs; unfold V2; have hpi := Real.pi_lt_d20
    have h1 : 4 / 3 + s - s ^ 3 / 12 ≤ 7 / 3 := by nlinarith [hs.1, hs.2, pow_nonneg hs.1 3]
    nlinarith [Real.pi_pos]
  have hV1_ge : 4 ≤ V1 := by unfold V1; linarith [Real.pi_gt_d20]
  have ht3_le : t ^ 3 ≤ 9 := by
    have : t ^ 3 ≤ ((103 : ℝ) / 50) ^ 3 := pow_le_pow_left₀ (by linarith) ht1 3
    norm_num at this; linarith
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  set i2 : Fin n := ⟨2, by omega⟩
  have hn1 : n = (n - 1) + 1 := by omega
  let eN : Fin n ≃ Fin ((n - 1) + 1) := finCongr hn1
  have hmpN : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm)
      (piCube3 ((n - 1) + 1)) (piCube3 n) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => unifCube3) eN.symm
  have htr := MeasureTheory.integral_map_equiv (μ := piCube3 ((n - 1) + 1))
    (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm) (fun P => isoInd1 r P i0)
  rw [hmpN.map_eq] at htr; rw [htr]
  have hint_tr : Integrable (fun Q => isoInd1 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm Q) i0)
      (piCube3 ((n - 1) + 1)) :=
    (hmpN.integrable_comp_emb (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm).measurableEmbedding).mpr
      (hint_I1 i0)
  rw [integral_piCube3_succ hint_tr]
  have hinner : ∀ u : Point3,
      (1 - V1 * t ^ 3 / (n : ℝ)) ^ (n - 1) ≤
        ∫ rest, isoInd1 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u rest)) i0 ∂piCube3 (n - 1) := by
    intro u
    have heq_f : (fun rest : Fin (n - 1) → Point3 =>
        isoInd1 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u rest)) i0) =
        fun rest => if ∀ k : Fin (n - 1), rest k ∉ Metric.closedBall u r then (1 : ℝ) else 0 := by
      funext rest; unfold isoInd1
      have hP0 : MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u rest) i0 = u := by
        have h : eN i0 = 0 := Fin.ext rfl
        rw [piCongrLeft_symm_apply, h, Fin.cons_zero]
      have hPk : ∀ k : Fin (n - 1),
          MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u rest) ⟨k.1 + 1, by omega⟩ = rest k := by
        intro k
        have h : eN ⟨k.1 + 1, by omega⟩ = k.succ := Fin.ext rfl
        rw [piCongrLeft_symm_apply, h, Fin.cons_succ]
      have hiff : (∀ k : Fin n, k ≠ i0 → r < dist (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u rest) i0)
          (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u rest) k)) ↔
          ∀ k : Fin (n - 1), rest k ∉ Metric.closedBall u r := by
        rw [hP0]
        constructor
        · intro h k hk
          have hlt := h ⟨k.1 + 1, by omega⟩ (by intro he; have := congrArg Fin.val he; simp [i0] at this)
          rw [hPk k, dist_comm] at hlt
          exact not_le.mpr hlt (Metric.mem_closedBall.mp hk)
        · intro h k hk0
          have hk1 : 1 ≤ k.1 := by have : k.1 ≠ 0 := fun he => hk0 (Fin.ext he); omega
          have heq : k = ⟨(k.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq, hPk ⟨k.1 - 1, by omega⟩, dist_comm]
          exact not_le.mp (fun hle => h ⟨k.1 - 1, by omega⟩ (Metric.mem_closedBall.mpr hle))
      simp [hiff]
    rw [heq_f, integral_empty_ind measurableSet_closedBall]
    have hv_le : (volume (Metric.closedBall u r ∩ unitCube3)).toReal ≤ V1 * t ^ 3 / (n : ℝ) := by
      have h1 : volume (Metric.closedBall u r ∩ unitCube3) ≤ volume (Metric.closedBall u r) :=
        measure_mono Set.inter_subset_left
      have h2 : volume (Metric.closedBall u r) = ENNReal.ofReal (V1 * t ^ 3 / (n : ℝ)) := by
        rw [volume_closedBall_point3 u hr_pos.le, hr3]; unfold V1; congr 1; ring
      rw [h2] at h1
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (by unfold V1; positivity [Real.pi_pos])] at h3
    have hnn : 0 ≤ 1 - V1 * t ^ 3 / (n : ℝ) := by
      have hV1_le : V1 ≤ 5 := by unfold V1; linarith [Real.pi_lt_d20]
      have hn150 : (150 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : V1 * t ^ 3 / (n : ℝ) ≤ 5 * 9 / 150 := by
        rw [div_le_iff₀ hn_pos]; nlinarith [ht3_le, hV1_le, hn150, pow_nonneg (by linarith : 0 ≤ t) 3]
      linarith
    exact pow_le_pow_left₀ hnn (by linarith) (n - 1)
  have hconst : (1 - V1 * t ^ 3 / (n : ℝ)) ^ (n - 1) = ∫ _ : Point3, (1 - V1 * t ^ 3 / (n : ℝ)) ^ (n - 1) ∂unifCube3 := by
    rw [MeasureTheory.integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hint_outer1 : Integrable (fun u : Point3 =>
      ∫ rest, isoInd1 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u rest)) i0 ∂piCube3 (n - 1)) unifCube3 :=
    integrable_piCube3_succ hint_tr
  rw [hconst]
  exact MeasureTheory.integral_mono (integrable_const _) hint_outer1 hinner

private theorem iso_k2_expect_ge {n : ℕ} (hn : 150 ≤ n) {t : ℝ}
    (ht0 : (43 : ℝ) / 50 ≤ t) (ht1 : t ≤ (103 : ℝ) / 50)
    (hint_I2 : ∀ i j : Fin n, Integrable (fun P => isoInd2 (t / (n : ℝ) ^ (1 / 3 : ℝ)) P i j) (piCube3 n)) :
    (1 - 2 * (t / (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 * (4 * Real.pi * t ^ 3 / (n : ℝ) *
      ∑ i ∈ Finset.range Nt,
        ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
          (1 - V2 (((i + 1 : ℕ) : ℝ) / (Nt : ℝ)) * t ^ 3 / (n : ℝ)) ^ (n - 2)) ≤
      ∫ P, isoInd2 (t / (n : ℝ) ^ (1 / 3 : ℝ)) P ⟨0, by omega⟩ ⟨1, by omega⟩ ∂piCube3 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set α : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hn_pos _
  have hα3 : α ^ 3 = (n : ℝ) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  set r : ℝ := t / α
  have hr_pos : 0 < r := div_pos (by linarith) hα_pos
  have hr3 : r ^ 3 = t ^ 3 / (n : ℝ) := by dsimp only [r]; rw [div_pow, hα3]
  have hr_le : 2 * r ≤ 1 := by
    have hα_ge : (5 : ℝ) ≤ α := by
      have h125 : (125 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 125 ≤ n)
      have hpow : (5 : ℝ) ^ 3 ≤ α ^ 3 := by linarith [hα3]
      nlinarith [sq_nonneg (α - 5)]
    dsimp only [r]; rw [mul_div_assoc', div_le_iff₀ hα_pos]; linarith
  have hV2_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, V2 s ≤ 9 := by
    intro s hs; unfold V2; have hpi := Real.pi_lt_d20
    have h1 : 4 / 3 + s - s ^ 3 / 12 ≤ 7 / 3 := by nlinarith [hs.1, hs.2, pow_nonneg hs.1 3]
    nlinarith [Real.pi_pos]
  have hV1_ge : 4 ≤ V1 := by unfold V1; linarith [Real.pi_gt_d20]
  have ht3_le : t ^ 3 ≤ 9 := by
    have : t ^ 3 ≤ ((103 : ℝ) / 50) ^ 3 := pow_le_pow_left₀ (by linarith) ht1 3
    norm_num at this; linarith
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  set i2 : Fin n := ⟨2, by omega⟩
  have hn2 : n = (n - 2) + 1 + 1 := by omega
  let eN : Fin n ≃ Fin ((n - 2) + 1 + 1) := finCongr hn2
  have hmpN : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm)
      (piCube3 ((n - 2) + 1 + 1)) (piCube3 n) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => unifCube3) eN.symm
  have htr := MeasureTheory.integral_map_equiv (μ := piCube3 ((n - 2) + 1 + 1))
    (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm) (fun P => isoInd2 r P i0 i1)
  rw [hmpN.map_eq] at htr; rw [htr]
  have hint_tr : Integrable (fun Q => isoInd2 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm Q) i0 i1)
      (piCube3 ((n - 2) + 1 + 1)) :=
    (hmpN.integrable_comp_emb (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm).measurableEmbedding).mpr
      (hint_I2 i0 i1)
  rw [integral_piCube3_succ hint_tr]
  have hnn_u : ∀ u : Point3, 0 ≤ ∫ Q', isoInd2 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i0 i1 ∂piCube3 ((n - 2) + 1) :=
    fun u => MeasureTheory.integral_nonneg fun Q' => by unfold isoInd2; split_ifs <;> norm_num
  have hsub_in : innerCube3 r ⊆ unitCube3 := fun x hx i => ⟨by linarith [(hx i).1, hr_pos], by linarith [(hx i).2, hr_pos]⟩
  have hint_outer2 : Integrable (fun u : Point3 =>
      ∫ Q', isoInd2 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i0 i1 ∂piCube3 ((n - 2) + 1)) unifCube3 :=
    integrable_piCube3_succ hint_tr
  have hrest_ge : (∫ u in innerCube3 r,
      ∫ Q', isoInd2 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i0 i1 ∂piCube3 ((n - 2) + 1) ∂unifCube3) ≤
      ∫ u, ∫ Q', isoInd2 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i0 i1 ∂piCube3 ((n - 2) + 1) ∂unifCube3 :=
    MeasureTheory.setIntegral_le_integral hint_outer2 (Filter.Eventually.of_forall hnn_u)
  refine le_trans ?_ hrest_ge
  let val2 : ℝ := 4 * Real.pi * t ^ 3 / (n : ℝ) *
    ∑ i ∈ Finset.range Nt,
      ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
        (1 - V2 (((i + 1 : ℕ) : ℝ) / (Nt : ℝ)) * t ^ 3 / (n : ℝ)) ^ (n - 2)
  have hu_lb : ∀ u ∈ innerCube3 r,
      val2 ≤ ∫ Q', isoInd2 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i0 i1 ∂piCube3 ((n - 2) + 1) := by
    intro u hu
    have hint_u : Integrable (fun Q' : Fin ((n - 2) + 1) → Point3 =>
        isoInd2 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i0 i1) (piCube3 ((n - 2) + 1)) := by
      have hcons_m := measurable_fin_cons (m := (n - 2) + 1) u
      have hI2_m : Measurable (fun P : Fin n → Point3 => isoInd2 r P i0 i1) := by
        have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
        have hms1 : MeasurableSet {P : Fin n → Point3 | dist (P i0) (P i1) ≤ r} :=
          measurableSet_le ((continuous_apply i0).dist (continuous_apply i1)).measurable measurable_const
        have hms2 : MeasurableSet {P : Fin n → Point3 | ∀ k : Fin n, k ≠ i0 → k ≠ i1 → r < dist (P i0) (P k) ∧ r < dist (P i1) (P k)} := by
          have : {P : Fin n → Point3 | ∀ k : Fin n, k ≠ i0 → k ≠ i1 → r < dist (P i0) (P k) ∧ r < dist (P i1) (P k)} =
              ⋂ k : Fin n, if k = i0 ∨ k = i1 then Set.univ else
                ((fun P : Fin n → Point3 => dist (P i0) (P k)) ⁻¹' Ioi r) ∩
                ((fun P : Fin n → Point3 => dist (P i1) (P k)) ⁻¹' Ioi r) := by
            ext P; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
            refine forall_congr' fun k => ?_
            by_cases hk : k = i0 ∨ k = i1
            · simp only [hk, ↓reduceIte, Set.mem_univ, iff_true]; rintro h1 h2; rcases hk with rfl | rfl <;> contradiction
            · push Not at hk; simp [hk]
          rw [this]; exact MeasurableSet.iInter fun k => by
            split_ifs
            · exact MeasurableSet.univ
            · exact (measurableSet_Ioi.preimage ((continuous_apply i0).dist (continuous_apply k)).measurable).inter
                (measurableSet_Ioi.preimage ((continuous_apply i1).dist (continuous_apply k)).measurable)
        have hms : MeasurableSet {P : Fin n → Point3 | i0 ≠ i1 ∧ dist (P i0) (P i1) ≤ r ∧
            ∀ k : Fin n, k ≠ i0 → k ≠ i1 → r < dist (P i0) (P k) ∧ r < dist (P i1) (P k)} := by
          have : {P : Fin n → Point3 | i0 ≠ i1 ∧ dist (P i0) (P i1) ≤ r ∧
              ∀ k : Fin n, k ≠ i0 → k ≠ i1 → r < dist (P i0) (P k) ∧ r < dist (P i1) (P k)} =
              {P | dist (P i0) (P i1) ≤ r} ∩ {P | ∀ k : Fin n, k ≠ i0 → k ≠ i1 → r < dist (P i0) (P k) ∧ r < dist (P i1) (P k)} := by
            ext P; simp [hne01]
          rw [this]; exact hms1.inter hms2
        exact Measurable.ite hms measurable_const measurable_const
      exact Integrable.mono' (integrable_const (1 : ℝ))
        ((hI2_m.comp ((MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm).measurable.comp hcons_m)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun Q' => by unfold isoInd2; split_ifs <;> norm_num)
    rw [integral_piCube3_succ hint_u]
    let g2 (v : Point3) : ℝ :=
      ∫ rest, isoInd2 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest))) i0 i1 ∂piCube3 (n - 2)
    have hg2_nn : ∀ v : Point3, 0 ≤ g2 v := fun v =>
      MeasureTheory.integral_nonneg fun rest => by unfold isoInd2; split_ifs <;> norm_num
    have hg2_int : Integrable g2 unifCube3 := integrable_piCube3_succ hint_u
    let sh (i : ℕ) : Set Point3 := (fun z => u + z) '' shell3D ((i : ℝ) / Nt * r) (((i + 1 : ℕ) : ℝ) / Nt * r)
    have hsh_meas : ∀ i, MeasurableSet (sh i) := fun i =>
      (Homeomorph.addLeft u).toMeasurableEquiv.measurableSet_image.mpr
        (measurableSet_closedBall.diff measurableSet_closedBall)
    have hsh_sub : ∀ i < Nt, sh i ⊆ unitCube3 := by
      intro i hi v hv
      rcases hv with ⟨z, ⟨hz1, _⟩, rfl⟩
      apply closedBall_subset_unitCube3 hu
      dsimp only; rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hz_le : ‖z‖ ≤ ((i + 1 : ℕ) : ℝ) / Nt * r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz1
      have hfrac : ((i + 1 : ℕ) : ℝ) / (Nt : ℝ) ≤ 1 := (div_le_one (by unfold Nt; norm_num)).mpr (by exact_mod_cast hi)
      exact le_trans hz_le (mul_le_of_le_one_left hr_pos.le hfrac)
    have hsh_disj : Set.PairwiseDisjoint (↑(Finset.range Nt) : Set ℕ) sh := by
      intro i _ j _ hne
      dsimp only [Function.onFun]; rw [Set.disjoint_left]
      rintro v ⟨z1, ⟨h1b, h1a⟩, rfl⟩ ⟨z2, ⟨h2b, h2a⟩, heq⟩
      have hz : z1 = z2 := add_left_cancel heq.symm
      subst hz
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at h1a h1b h2a h2b
      rcases lt_or_gt_of_ne hne with hij | hji
      · have hle : ((i + 1 : ℕ) : ℝ) / Nt * r ≤ (j : ℝ) / Nt * r := by
          have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
          gcongr
        linarith
      · have hle : ((j + 1 : ℕ) : ℝ) / Nt * r ≤ (i : ℝ) / Nt * r := by
          have : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
          gcongr
        linarith
    have hsum_shells : (∑ i ∈ Finset.range Nt, ∫ v in sh i, g2 v ∂unifCube3) ≤ ∫ v, g2 v ∂unifCube3 := by
      rw [← MeasureTheory.integral_biUnion_finset (Finset.range Nt) (fun i _ => hsh_meas i) hsh_disj
        (fun i _ => hg2_int.integrableOn)]
      exact MeasureTheory.setIntegral_le_integral hg2_int (Filter.Eventually.of_forall hg2_nn)
    refine le_trans ?_ hsum_shells
    dsimp only [val2]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i hi
    have hi_lt : i < Nt := Finset.mem_range.mp hi
    have hgv_lb : ∀ v ∈ sh i,
        (1 - V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ)) ^ (n - 2) ≤ g2 v := by
      intro v hv
      rcases hv with ⟨z, ⟨hzb, _⟩, rfl⟩
      have hdist_le : dist u (u + z) ≤ ((i + 1 : ℕ) : ℝ) / Nt * r := by
        rw [dist_self_add_right]; simpa [Metric.mem_closedBall, dist_zero_right] using hzb
      have hfrac : ((i + 1 : ℕ) : ℝ) / (Nt : ℝ) ≤ 1 := (div_le_one (by unfold Nt; norm_num)).mpr (by exact_mod_cast hi_lt)
      have hduv_le_r : dist u (u + z) ≤ r := le_trans hdist_le (mul_le_of_le_one_left hr_pos.le hfrac)
      have heq_f : (fun rest : Fin (n - 2) → Point3 =>
          isoInd2 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + z) rest))) i0 i1) =
          fun rest => if ∀ k : Fin (n - 2), rest k ∉ Metric.closedBall u r ∪ Metric.closedBall (u + z) r then (1 : ℝ) else 0 := by
        funext rest; unfold isoInd2
        have hP0 : MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + z) rest)) i0 = u := by
          have h : eN i0 = 0 := Fin.ext rfl
          rw [piCongrLeft_symm_apply, h, Fin.cons_zero]
        have hP1 : MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + z) rest)) i1 = u + z := by
          have h : eN i1 = (0 : Fin ((n - 2) + 1)).succ := Fin.ext rfl
          rw [piCongrLeft_symm_apply, h, Fin.cons_succ, Fin.cons_zero]
        have hPk : ∀ k : Fin (n - 2),
            MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + z) rest)) ⟨k.1 + 2, by omega⟩ = rest k := by
          intro k
          have h : eN ⟨k.1 + 2, by omega⟩ = k.succ.succ := Fin.ext rfl
          rw [piCongrLeft_symm_apply, h, Fin.cons_succ, Fin.cons_succ]
        have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
        rw [hP0, hP1]
        have hiff : (∀ k : Fin n, k ≠ i0 → k ≠ i1 →
            r < dist u (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + z) rest)) k) ∧
            r < dist (u + z) (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + z) rest)) k)) ↔
            ∀ k : Fin (n - 2), rest k ∉ Metric.closedBall u r ∪ Metric.closedBall (u + z) r := by
          constructor
          · intro h k hk
            have hlt := h ⟨k.1 + 2, by omega⟩
              (by intro he; have := congrArg Fin.val he; simp [i0] at this)
              (by intro he; have := congrArg Fin.val he; simp [i1] at this)
            rw [hPk k] at hlt
            rcases hk with h1 | h2
            · exact not_le.mpr hlt.1 (by simpa [dist_comm] using Metric.mem_closedBall.mp h1)
            · exact not_le.mpr hlt.2 (by simpa [dist_comm] using Metric.mem_closedBall.mp h2)
          · intro h k hk0 hk1
            have hk2 : 2 ≤ k.1 := by
              have h0 : k.1 ≠ 0 := fun he => hk0 (Fin.ext he)
              have h1 : k.1 ≠ 1 := fun he => hk1 (Fin.ext he)
              omega
            have heq : k = ⟨(k.1 - 2) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [heq, hPk ⟨k.1 - 2, by omega⟩]
            have hnot := h ⟨k.1 - 2, by omega⟩
            exact ⟨not_le.mp fun hle => hnot (Or.inl (Metric.mem_closedBall.mpr (by rwa [dist_comm]))),
                   not_le.mp fun hle => hnot (Or.inr (Metric.mem_closedBall.mpr (by rwa [dist_comm])))⟩
        by_cases hcond : ∀ k : Fin (n - 2), rest k ∉ Metric.closedBall u r ∪ Metric.closedBall (u + z) r
        · trans (1 : ℝ)
          · exact ite_eq_left_iff.mpr fun h => absurd ⟨hne01, hduv_le_r, hiff.mpr hcond⟩ h
          · exact (ite_eq_left_iff.mpr fun h => absurd hcond h).symm
        · trans (0 : ℝ)
          · exact ite_eq_right_iff.mpr fun h => absurd (hiff.mp h.2.2) hcond
          · exact (ite_eq_right_iff.mpr fun h => absurd h hcond).symm
      have hemp2 : (∫ rest : Fin (n - 2) → Point3,
          if ∀ k : Fin (n - 2), rest k ∉ Metric.closedBall u r ∪ Metric.closedBall (u + z) r then (1 : ℝ) else 0 ∂piCube3 (n - 2)) =
          (1 - (volume ((Metric.closedBall u r ∪ Metric.closedBall (u + z) r) ∩ unitCube3)).toReal) ^ (n - 2) := by
        convert integral_empty_ind (m := n - 2) (S := Metric.closedBall u r ∪ Metric.closedBall (u + z) r)
          (measurableSet_closedBall.union measurableSet_closedBall)
      dsimp only [g2]; rw [heq_f, hemp2]
      have hvol_ub : (volume ((Metric.closedBall u r ∪ Metric.closedBall (u + z) r) ∩ unitCube3)).toReal ≤
          V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ) := by
        have h1 : volume ((Metric.closedBall u r ∪ Metric.closedBall (u + z) r) ∩ unitCube3) ≤
            volume (Metric.closedBall u r ∪ Metric.closedBall (u + z) r) := measure_mono Set.inter_subset_left
        have h2 : volume (Metric.closedBall u r ∪ Metric.closedBall (u + z) r) =
            ENNReal.ofReal (V2 (dist u (u + z) / r) * r ^ 3) := by
          have h := volume_union_two_closedBalls u (u + z) hr_pos (by linarith)
          convert h using 2
          unfold V2 v2Coeff; field_simp [hr_pos.ne']
        have hV2_mono : V2 (dist u (u + z) / r) ≤ V2 (((i + 1 : ℕ) : ℝ) / Nt) :=
          V2_monoOn ⟨div_nonneg dist_nonneg hr_pos.le, (div_le_one hr_pos).mpr hduv_le_r⟩
            ⟨by positivity, hfrac⟩ ((div_le_iff₀ hr_pos).mpr hdist_le)
        have h3 : volume ((Metric.closedBall u r ∪ Metric.closedBall (u + z) r) ∩ unitCube3) ≤
            ENNReal.ofReal (V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ)) := by
          refine le_trans h1 ?_; rw [h2, hr3]
          exact ENNReal.ofReal_le_ofReal (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hV2_mono (by positivity))
        have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
        rwa [ENNReal.toReal_ofReal (by
          have hV2_nn : 0 ≤ V2 (((i + 1 : ℕ) : ℝ) / Nt) := by linarith [V2_ge_V1 (by positivity) hfrac, hV1_ge]
          have ht_nn : 0 ≤ t := by linarith
          positivity)] at h4
      have hnn : 0 ≤ 1 - V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ) := by
        have hv2_9 := hV2_le (((i + 1 : ℕ) : ℝ) / Nt) ⟨by positivity, hfrac⟩
        have hn150 : (150 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have : V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ) ≤ 9 * 9 / 150 := by
          rw [div_le_iff₀ hn_pos]; nlinarith [ht3_le, hv2_9, hn150, pow_nonneg (by linarith : 0 ≤ t) 3]
        linarith
      exact pow_le_pow_left₀ hnn (by linarith) (n - 2)
    have hvol_sh : (unifCube3 (sh i)).toReal =
        (4 * Real.pi * t ^ 3 / (n : ℝ)) * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) := by
      unfold unifCube3
      rw [Measure.restrict_apply (hsh_meas i), Set.inter_eq_left.mpr (hsh_sub i hi_lt)]
      dsimp only [sh]
      have himg : (fun z => u + z) '' shell3D ((i : ℝ) / Nt * r) (((i + 1 : ℕ) : ℝ) / Nt * r) =
          (fun z => (-u) + z) ⁻¹' shell3D ((i : ℝ) / Nt * r) (((i + 1 : ℕ) : ℝ) / Nt * r) := by
        ext w; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨z, hz, h⟩ => by rw [← h]; simpa [add_assoc] using hz,
          fun hw => ⟨-u + w, hw, by abel⟩⟩
      rw [himg, measure_preimage_add, volume_shell3D (by unfold Nt; positivity) (by
        have : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
        gcongr)]
      rw [ENNReal.toReal_ofReal (by
        have h1 : ((i : ℝ) / Nt * r) ^ 3 ≤ (((i + 1 : ℕ) : ℝ) / Nt * r) ^ 3 :=
          pow_le_pow_left₀ (by unfold Nt; positivity) (by
            have : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
            gcongr) 3
        positivity [Real.pi_pos, sub_nonneg.mpr h1])]
      have hsub : i ^ 3 ≤ (i + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ i) 3
      rw [Nat.cast_sub hsub, mul_pow, mul_pow, ← sub_mul, hr3]
      push_cast; field_simp [hn_pos.ne', (by unfold Nt; norm_num : (Nt : ℝ) ≠ 0)]
    have hconst_int : (4 * Real.pi * t ^ 3 / (n : ℝ)) *
        (((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
          (1 - V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ)) ^ (n - 2)) =
        ∫ _ in sh i, (1 - V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ)) ^ (n - 2) ∂unifCube3 := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol_sh]; ring
    rw [hconst_int]
    exact MeasureTheory.setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
      hg2_int.integrableOn (hsh_meas i) hgv_lb
  have hvol_in : (unifCube3 (innerCube3 r)).toReal = (1 - 2 * r) ^ 3 := by
    unfold unifCube3
    rw [Measure.restrict_apply (innerCube3_measurableSet r), Set.inter_eq_left.mpr hsub_in,
        volume_innerCube3 hr_pos.le hr_le, ENNReal.toReal_ofReal (pow_nonneg (by linarith) 3)]
  have hconst_u : (1 - 2 * r) ^ 3 * val2 = ∫ _ in innerCube3 r, val2 ∂unifCube3 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol_in]
  rw [hconst_u]
  exact MeasureTheory.setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
    hint_outer2.integrableOn (innerCube3_measurableSet r) hu_lb

private lemma measurable_isoInd3 {n : ℕ} (r : ℝ) (i0 i1 i2 : Fin n)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    Measurable (fun P : Fin n → Point3 => isoInd3 r P i0 i1 i2) := by
  have hms1 : MeasurableSet {P : Fin n → Point3 | dist (P i0) (P i1) ≤ r} :=
    measurableSet_le ((continuous_apply i0).dist (continuous_apply i1)).measurable measurable_const
  have hms2 : MeasurableSet {P : Fin n → Point3 | dist (P i0) (P i2) ≤ r} :=
    measurableSet_le ((continuous_apply i0).dist (continuous_apply i2)).measurable measurable_const
  have hms3 : MeasurableSet {P : Fin n → Point3 | ∀ m : Fin n, m ≠ i0 → m ≠ i1 → m ≠ i2 →
      r < dist (P i0) (P m) ∧ r < dist (P i1) (P m) ∧ r < dist (P i2) (P m)} := by
    have : {P : Fin n → Point3 | ∀ m : Fin n, m ≠ i0 → m ≠ i1 → m ≠ i2 →
        r < dist (P i0) (P m) ∧ r < dist (P i1) (P m) ∧ r < dist (P i2) (P m)} =
        ⋂ m : Fin n, if m = i0 ∨ m = i1 ∨ m = i2 then Set.univ else
          ((fun P : Fin n → Point3 => dist (P i0) (P m)) ⁻¹' Ioi r) ∩
          ((fun P : Fin n → Point3 => dist (P i1) (P m)) ⁻¹' Ioi r) ∩
          ((fun P : Fin n → Point3 => dist (P i2) (P m)) ⁻¹' Ioi r) := by
      ext P; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun m => ?_
      by_cases hm : m = i0 ∨ m = i1 ∨ m = i2
      · simp only [hm, ↓reduceIte, Set.mem_univ, iff_true]; rintro h1 h2 h3; rcases hm with rfl | rfl | rfl <;> contradiction
      · push Not at hm; simp [hm, and_assoc]
    rw [this]; exact MeasurableSet.iInter fun m => by
      split_ifs
      · exact MeasurableSet.univ
      · exact ((measurableSet_Ioi.preimage ((continuous_apply i0).dist (continuous_apply m)).measurable).inter
          (measurableSet_Ioi.preimage ((continuous_apply i1).dist (continuous_apply m)).measurable)).inter
          (measurableSet_Ioi.preimage ((continuous_apply i2).dist (continuous_apply m)).measurable)
  have hms_jl : MeasurableSet {P : Fin n → Point3 | dist (P i1) (P i2) ≤ r} :=
    measurableSet_le ((continuous_apply i1).dist (continuous_apply i2)).measurable measurable_const
  have hms : MeasurableSet {P : Fin n → Point3 | i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
      dist (P i0) (P i1) ≤ r ∧ dist (P i0) (P i2) ≤ r ∧
      ∀ m : Fin n, m ≠ i0 → m ≠ i1 → m ≠ i2 → r < dist (P i0) (P m) ∧ r < dist (P i1) (P m) ∧ r < dist (P i2) (P m)} := by
    have : {P : Fin n → Point3 | i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
        dist (P i0) (P i1) ≤ r ∧ dist (P i0) (P i2) ≤ r ∧
        ∀ m : Fin n, m ≠ i0 → m ≠ i1 → m ≠ i2 → r < dist (P i0) (P m) ∧ r < dist (P i1) (P m) ∧ r < dist (P i2) (P m)} =
        {P | dist (P i0) (P i1) ≤ r} ∩ ({P | dist (P i0) (P i2) ≤ r} ∩
        {P | ∀ m : Fin n, m ≠ i0 → m ≠ i1 → m ≠ i2 → r < dist (P i0) (P m) ∧ r < dist (P i1) (P m) ∧ r < dist (P i2) (P m)}) := by
      ext P; simp [h01, h02, h12]
    rw [this]; exact hms1.inter (hms2.inter hms3)
  exact Measurable.ite hms (Measurable.ite hms_jl measurable_const measurable_const) measurable_const

private lemma iso_k3_shell_scal {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ)) {t r : ℝ}
    (hr3 : r ^ 3 = t ^ 3 / (n : ℝ)) (i j : ℕ) :
    (16 * Real.pi ^ 2 * t ^ 6 / ((n : ℝ) ^ 2)) *
      (((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((j + 1) ^ 3 - j ^ 3 : ℕ) : ℝ)) / (9 * (N3 : ℝ) ^ 6)) =
    (4 * Real.pi / 3 * ((((i + 1 : ℕ) : ℝ) / (N3 : ℝ) * r) ^ 3 - ((i : ℝ) / (N3 : ℝ) * r) ^ 3)) *
    (4 * Real.pi / 3 * ((((j + 1 : ℕ) : ℝ) / (N3 : ℝ) * r) ^ 3 - ((j : ℝ) / (N3 : ℝ) * r) ^ 3)) := by
  have hsi : i ^ 3 ≤ (i + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ i) 3
  have hsj : j ^ 3 ≤ (j + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ j) 3
  have hN3_ne : (N3 : ℝ) ≠ 0 := by unfold N3; norm_num
  rw [Nat.cast_sub hsi, Nat.cast_sub hsj, mul_pow, mul_pow, mul_pow, mul_pow,
    ← sub_mul, ← sub_mul, hr3, div_pow, div_pow, div_pow, div_pow]
  push_cast; field_simp [hn_pos.ne', hN3_ne]; ring

private lemma iso_k3_rest_ge {n : ℕ} (hn : 150 ≤ n) {t r : ℝ}
    (ht0 : (43 : ℝ) / 50 ≤ t) (ht1 : t ≤ (103 : ℝ) / 50)
    (hr_pos : 0 < r) (hr3 : r ^ 3 = t ^ 3 / (n : ℝ))
    (eN : Fin n ≃ Fin ((n - 3) + 1 + 1 + 1)) (heN : ∀ k : Fin n, (eN k).1 = k.1)
    {u zv zw : Point3} {i j : ℕ} (hi_lt : i < N3) (hj_lt : j < N3)
    (hdv_hi : dist u (u + zv) ≤ ((i + 1 : ℕ) : ℝ) / N3 * r)
    (hdw_hi : dist u (u + zw) ≤ ((j + 1 : ℕ) : ℝ) / N3 * r) :
    (if dist (u + zv) (u + zw) ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) *
      (1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3) ≤
      ∫ rest, isoInd3 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm
        (Fin.cons u (Fin.cons (u + zv) (Fin.cons (u + zw) rest))))
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ∂piCube3 (n - 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hV2_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, V2 s ≤ 9 := by
    intro s hs; unfold V2; have hpi := Real.pi_lt_d20
    have h1 : 4 / 3 + s - s ^ 3 / 12 ≤ 7 / 3 := by nlinarith [hs.1, hs.2, pow_nonneg hs.1 3]
    nlinarith [Real.pi_pos]
  have hV1_ge : 4 ≤ V1 := by unfold V1; linarith [Real.pi_gt_d20]
  have ht3_le : t ^ 3 ≤ 9 := by
    have : t ^ 3 ≤ ((103 : ℝ) / 50) ^ 3 := pow_le_pow_left₀ (by linarith) ht1 3
    norm_num at this; linarith
  have hfrac_i : ((i + 1 : ℕ) : ℝ) / (N3 : ℝ) ≤ 1 := (div_le_one (by unfold N3; norm_num)).mpr (by exact_mod_cast hi_lt)
  have hfrac_j : ((j + 1 : ℕ) : ℝ) / (N3 : ℝ) ≤ 1 := (div_le_one (by unfold N3; norm_num)).mpr (by exact_mod_cast hj_lt)
  have hdv_le_r : dist u (u + zv) ≤ r := le_trans hdv_hi (mul_le_of_le_one_left hr_pos.le hfrac_i)
  have hdw_le_r : dist u (u + zw) ≤ r := le_trans hdw_hi (mul_le_of_le_one_left hr_pos.le hfrac_j)
  have hbase_nn : 0 ≤ 1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ) := by
    have hv2i := hV2_le (((i + 1 : ℕ) : ℝ) / N3) ⟨by positivity, hfrac_i⟩
    have hv2j := hV2_le (((j + 1 : ℕ) : ℝ) / N3) ⟨by positivity, hfrac_j⟩
    have hn150 : (150 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcoeff : V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1 ≤ 14 := by linarith
    have : (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ) ≤ 14 * 9 / 150 := by
      rw [div_le_iff₀ hn_pos]; nlinarith [ht3_le, hcoeff, hn150, pow_nonneg (by linarith : 0 ≤ t) 3]
    linarith
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  set i2 : Fin n := ⟨2, by omega⟩
  have heq_f : (fun rest : Fin (n - 3) → Point3 =>
      isoInd3 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm
        (Fin.cons u (Fin.cons (u + zv) (Fin.cons (u + zw) rest)))) i0 i1 i2) =
      fun rest => (if dist (u + zv) (u + zw) ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) *
        (if ∀ k : Fin (n - 3), rest k ∉ Metric.closedBall u r ∪ Metric.closedBall (u + zv) r ∪ Metric.closedBall (u + zw) r
         then (1 : ℝ) else 0) := by
    funext rest; unfold isoInd3
    have hP0 : MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + zv) (Fin.cons (u + zw) rest))) i0 = u := by
      have h : eN i0 = 0 := Fin.ext (heN i0)
      rw [piCongrLeft_symm_apply, h, Fin.cons_zero]
    have hP1 : MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + zv) (Fin.cons (u + zw) rest))) i1 = u + zv := by
      have h : eN i1 = (0 : Fin ((n - 3) + 1 + 1)).succ := Fin.ext (heN i1)
      rw [piCongrLeft_symm_apply, h, Fin.cons_succ, Fin.cons_zero]
    have hP2 : MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + zv) (Fin.cons (u + zw) rest))) i2 = u + zw := by
      have h : eN i2 = (0 : Fin ((n - 3) + 1)).succ.succ := Fin.ext (heN i2)
      rw [piCongrLeft_symm_apply, h, Fin.cons_succ, Fin.cons_succ, Fin.cons_zero]
    have hPk : ∀ k : Fin (n - 3),
        MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + zv) (Fin.cons (u + zw) rest))) ⟨k.1 + 3, by omega⟩ = rest k := by
      intro k
      have h : eN ⟨k.1 + 3, by omega⟩ = k.succ.succ.succ := Fin.ext (by rw [heN]; rfl)
      rw [piCongrLeft_symm_apply, h, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
    have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
    rw [hP0, hP1, hP2]
    have hiff : (∀ m : Fin n, m ≠ i0 → m ≠ i1 → m ≠ i2 →
        r < dist u (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + zv) (Fin.cons (u + zw) rest))) m) ∧
        r < dist (u + zv) (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + zv) (Fin.cons (u + zw) rest))) m) ∧
        r < dist (u + zw) (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + zv) (Fin.cons (u + zw) rest))) m)) ↔
        ∀ k : Fin (n - 3), rest k ∉ Metric.closedBall u r ∪ Metric.closedBall (u + zv) r ∪ Metric.closedBall (u + zw) r := by
      constructor
      · intro h k hk
        have hlt := h ⟨k.1 + 3, by omega⟩
          (by intro he; have := congrArg Fin.val he; simp [i0] at this)
          (by intro he; have := congrArg Fin.val he; simp [i1] at this)
          (by intro he; have := congrArg Fin.val he; simp [i2] at this)
        rw [hPk k] at hlt
        rcases hk with (h1 | h2) | h3
        · exact not_le.mpr hlt.1 (by simpa [dist_comm] using Metric.mem_closedBall.mp h1)
        · exact not_le.mpr hlt.2.1 (by simpa [dist_comm] using Metric.mem_closedBall.mp h2)
        · exact not_le.mpr hlt.2.2 (by simpa [dist_comm] using Metric.mem_closedBall.mp h3)
      · intro h m hm0 hm1 hm2
        have hm3 : 3 ≤ m.1 := by
          have h0 : m.1 ≠ 0 := fun he => hm0 (Fin.ext he)
          have h1 : m.1 ≠ 1 := fun he => hm1 (Fin.ext he)
          have h2 : m.1 ≠ 2 := fun he => hm2 (Fin.ext he)
          omega
        have heq : m = ⟨(m.1 - 3) + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, hPk ⟨m.1 - 3, by omega⟩]
        have hnot := h ⟨m.1 - 3, by omega⟩
        exact ⟨not_le.mp fun hle => hnot (Or.inl (Or.inl (Metric.mem_closedBall.mpr (by rwa [dist_comm])))),
               not_le.mp fun hle => hnot (Or.inl (Or.inr (Metric.mem_closedBall.mpr (by rwa [dist_comm])))),
               not_le.mp fun hle => hnot (Or.inr (Metric.mem_closedBall.mpr (by rwa [dist_comm])))⟩
    by_cases hcond : ∀ k : Fin (n - 3), rest k ∉ Metric.closedBall u r ∪ Metric.closedBall (u + zv) r ∪ Metric.closedBall (u + zw) r
    · have hL : (if i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧ dist u (u + zv) ≤ r ∧ dist u (u + zw) ≤ r ∧
          ∀ m : Fin n, m ≠ i0 → m ≠ i1 → m ≠ i2 →
            r < dist u (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + zv) (Fin.cons (u + zw) rest))) m) ∧
            r < dist (u + zv) (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + zv) (Fin.cons (u + zw) rest))) m) ∧
            r < dist (u + zw) (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + zv) (Fin.cons (u + zw) rest))) m)
          then (if dist (u + zv) (u + zw) ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) else 0) =
          (if dist (u + zv) (u + zw) ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) :=
        ite_eq_left_iff.mpr fun h => absurd ⟨h01, h02, h12, hdv_le_r, hdw_le_r, hiff.mpr hcond⟩ h
      have hR : (if ∀ k : Fin (n - 3), rest k ∉ Metric.closedBall u r ∪ Metric.closedBall (u + zv) r ∪ Metric.closedBall (u + zw) r
          then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun h => absurd hcond h
      rw [hL, hR, mul_one]
    · have hL : (if i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧ dist u (u + zv) ≤ r ∧ dist u (u + zw) ≤ r ∧
          ∀ m : Fin n, m ≠ i0 → m ≠ i1 → m ≠ i2 →
            r < dist u (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + zv) (Fin.cons (u + zw) rest))) m) ∧
            r < dist (u + zv) (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + zv) (Fin.cons (u + zw) rest))) m) ∧
            r < dist (u + zw) (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + zv) (Fin.cons (u + zw) rest))) m)
          then (if dist (u + zv) (u + zw) ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h => absurd (hiff.mp h.2.2.2.2.2) hcond
      have hR : (if ∀ k : Fin (n - 3), rest k ∉ Metric.closedBall u r ∪ Metric.closedBall (u + zv) r ∪ Metric.closedBall (u + zw) r
          then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h => absurd h hcond
      rw [hL, hR, mul_zero]
  have hemp3 : (∫ rest : Fin (n - 3) → Point3,
      if ∀ k : Fin (n - 3), rest k ∉ Metric.closedBall u r ∪ Metric.closedBall (u + zv) r ∪ Metric.closedBall (u + zw) r then (1 : ℝ) else 0 ∂piCube3 (n - 3)) =
      (1 - (volume ((Metric.closedBall u r ∪ Metric.closedBall (u + zv) r ∪ Metric.closedBall (u + zw) r) ∩ unitCube3)).toReal) ^ (n - 3) := by
    convert integral_empty_ind (m := n - 3)
      (S := Metric.closedBall u r ∪ Metric.closedBall (u + zv) r ∪ Metric.closedBall (u + zw) r)
      ((measurableSet_closedBall.union measurableSet_closedBall).union measurableSet_closedBall)
  rw [heq_f, MeasureTheory.integral_const_mul, hemp3]
  apply mul_le_mul_of_nonneg_left _ (by split_ifs <;> norm_num)
  have hvol_ub : (volume ((Metric.closedBall u r ∪ Metric.closedBall (u + zv) r ∪ Metric.closedBall (u + zw) r) ∩ unitCube3)).toReal ≤
      (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ) := by
    have h1 : volume ((Metric.closedBall u r ∪ Metric.closedBall (u + zv) r ∪ Metric.closedBall (u + zw) r) ∩ unitCube3) ≤
        volume (Metric.closedBall u r ∪ Metric.closedBall (u + zv) r ∪ Metric.closedBall (u + zw) r) :=
      measure_mono Set.inter_subset_left
    have h2 := volume_union_three_closedBalls_le u (u + zv) (u + zw) hr_pos (by linarith) (by linarith)
    have hV2i : V2 (dist u (u + zv) / r) ≤ V2 (((i + 1 : ℕ) : ℝ) / N3) :=
      V2_monoOn ⟨div_nonneg dist_nonneg hr_pos.le, (div_le_one hr_pos).mpr hdv_le_r⟩
        ⟨by positivity, hfrac_i⟩ ((div_le_iff₀ hr_pos).mpr hdv_hi)
    have hV2j : V2 (dist u (u + zw) / r) ≤ V2 (((j + 1 : ℕ) : ℝ) / N3) :=
      V2_monoOn ⟨div_nonneg dist_nonneg hr_pos.le, (div_le_one hr_pos).mpr hdw_le_r⟩
        ⟨by positivity, hfrac_j⟩ ((div_le_iff₀ hr_pos).mpr hdw_hi)
    have h3 : volume ((Metric.closedBall u r ∪ Metric.closedBall (u + zv) r ∪ Metric.closedBall (u + zw) r) ∩ unitCube3) ≤
        ENNReal.ofReal ((V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) := by
      refine le_trans (le_trans h1 h2) ?_
      apply ENNReal.ofReal_le_ofReal
      have heq_r3 : (v2Coeff (dist u (u + zv) / r) + v2Coeff (dist u (u + zw) / r) - 4 * Real.pi / 3) * r ^ 3 =
          (V2 (dist u (u + zv) / r) + V2 (dist u (u + zw) / r) - V1) * t ^ 3 / (n : ℝ) := by
        rw [hr3]; unfold V2 v2Coeff V1; ring
      rw [heq_r3, mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rwa [ENNReal.toReal_ofReal (by
      have hcv_nn : 0 ≤ V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1 := by
        linarith [V2_ge_V1 (by positivity) hfrac_i, V2_ge_V1 (by positivity) hfrac_j, hV1_ge]
      have ht_nn : 0 ≤ t := by linarith
      positivity)] at h4
  exact pow_le_pow_left₀ hbase_nn (by linarith) (n - 3)

private theorem iso_k3_expect_ge {n : ℕ} (hn : 150 ≤ n) {t : ℝ}
    (ht0 : (43 : ℝ) / 50 ≤ t) (ht1 : t ≤ (103 : ℝ) / 50)
    (hint_I3 : ∀ i j l : Fin n, Integrable (fun P => isoInd3 (t / (n : ℝ) ^ (1 / 3 : ℝ)) P i j l) (piCube3 n)) :
    (1 - 2 * (t / (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 * (16 * Real.pi ^ 2 * t ^ 6 / ((n : ℝ) ^ 2) *
      ∑ i ∈ Finset.range N3, ∑ j ∈ Finset.range N3, isoK3F3 n t i j) ≤
      ∫ P, isoInd3 (t / (n : ℝ) ^ (1 / 3 : ℝ)) P ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ∂piCube3 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set α : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hn_pos _
  have hα3 : α ^ 3 = (n : ℝ) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  set r : ℝ := t / α
  have hr_pos : 0 < r := div_pos (by linarith) hα_pos
  have hr3 : r ^ 3 = t ^ 3 / (n : ℝ) := by dsimp only [r]; rw [div_pow, hα3]
  have hr_le : 2 * r ≤ 1 := by
    have hα_ge : (5 : ℝ) ≤ α := by
      have h125 : (125 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 125 ≤ n)
      have hpow : (5 : ℝ) ^ 3 ≤ α ^ 3 := by linarith [hα3]
      nlinarith [sq_nonneg (α - 5)]
    dsimp only [r]; rw [mul_div_assoc', div_le_iff₀ hα_pos]; linarith
  have hV2_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, V2 s ≤ 9 := by
    intro s hs; unfold V2; have hpi := Real.pi_lt_d20
    have h1 : 4 / 3 + s - s ^ 3 / 12 ≤ 7 / 3 := by nlinarith [hs.1, hs.2, pow_nonneg hs.1 3]
    nlinarith [Real.pi_pos]
  have hV1_ge : 4 ≤ V1 := by unfold V1; linarith [Real.pi_gt_d20]
  have ht3_le : t ^ 3 ≤ 9 := by
    have : t ^ 3 ≤ ((103 : ℝ) / 50) ^ 3 := pow_le_pow_left₀ (by linarith) ht1 3
    norm_num at this; linarith
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  set i2 : Fin n := ⟨2, by omega⟩
  have hn3 : n = (n - 3) + 1 + 1 + 1 := by omega
  let eN : Fin n ≃ Fin ((n - 3) + 1 + 1 + 1) := finCongr hn3
  have hmpN : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm)
      (piCube3 ((n - 3) + 1 + 1 + 1)) (piCube3 n) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => unifCube3) eN.symm
  have htr := MeasureTheory.integral_map_equiv (μ := piCube3 ((n - 3) + 1 + 1 + 1))
    (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm) (fun P => isoInd3 r P i0 i1 i2)
  rw [hmpN.map_eq] at htr; rw [htr]
  have hint_tr : Integrable (fun Q => isoInd3 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm Q) i0 i1 i2)
      (piCube3 ((n - 3) + 1 + 1 + 1)) :=
    (hmpN.integrable_comp_emb (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm).measurableEmbedding).mpr
      (hint_I3 i0 i1 i2)
  rw [integral_piCube3_succ hint_tr]
  have hnn_u : ∀ u : Point3, 0 ≤ ∫ Q', isoInd3 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i0 i1 i2 ∂piCube3 ((n - 3) + 1 + 1) :=
    fun u => MeasureTheory.integral_nonneg fun Q' => by unfold isoInd3; split_ifs <;> norm_num
  have hsub_in : innerCube3 r ⊆ unitCube3 := fun x hx i => ⟨by linarith [(hx i).1, hr_pos], by linarith [(hx i).2, hr_pos]⟩
  have hint_outer3 : Integrable (fun u : Point3 =>
      ∫ Q', isoInd3 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i0 i1 i2 ∂piCube3 ((n - 3) + 1 + 1)) unifCube3 :=
    integrable_piCube3_succ hint_tr
  refine le_trans ?_ (MeasureTheory.setIntegral_le_integral (s := innerCube3 r) hint_outer3 (Filter.Eventually.of_forall hnn_u))
  let val3 : ℝ := 16 * Real.pi ^ 2 * t ^ 6 / ((n : ℝ) ^ 2) *
    ∑ i ∈ Finset.range N3, ∑ j ∈ Finset.range N3, (isoK3F3 n t) i j
  have hvol_in : (unifCube3 (innerCube3 r)).toReal = (1 - 2 * r) ^ 3 := by
    unfold unifCube3
    rw [Measure.restrict_apply (innerCube3_measurableSet r), Set.inter_eq_left.mpr hsub_in,
        volume_innerCube3 hr_pos.le hr_le, ENNReal.toReal_ofReal (pow_nonneg (by linarith) 3)]
  have hconst_u : (1 - 2 * r) ^ 3 * val3 = ∫ _ in innerCube3 r, val3 ∂unifCube3 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol_in]
  rw [hconst_u]
  refine MeasureTheory.setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
    hint_outer3.integrableOn (innerCube3_measurableSet r) fun u hu => ?_
  have hI3_m : Measurable (fun P : Fin n → Point3 => isoInd3 r P i0 i1 i2) :=
    measurable_isoInd3 r i0 i1 i2
      (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this)
      (by intro h; have := congrArg Fin.val h; simp [i0, i2] at this)
      (by intro h; have := congrArg Fin.val h; simp [i1, i2] at this)
  have hint_u : Integrable (fun Q' : Fin ((n - 3) + 1 + 1) → Point3 =>
      isoInd3 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i0 i1 i2)
      (piCube3 ((n - 3) + 1 + 1)) := by
    have hcons_m := measurable_fin_cons (m := (n - 3) + 1 + 1) u
    exact Integrable.mono' (integrable_const (1 : ℝ))
      (hI3_m.comp ((MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm).measurable.comp hcons_m)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Q' => by unfold isoInd3; split_ifs <;> norm_num)
  rw [integral_piCube3_succ hint_u]
  let sh3 (k : ℕ) : Set Point3 := (fun z => u + z) '' shell3D ((k : ℝ) / N3 * r) (((k + 1 : ℕ) : ℝ) / N3 * r)
  have hsh3_meas : ∀ k, MeasurableSet (sh3 k) := fun k =>
    (Homeomorph.addLeft u).toMeasurableEquiv.measurableSet_image.mpr
      (measurableSet_closedBall.diff measurableSet_closedBall)
  have hsh3_sub : ∀ k < N3, sh3 k ⊆ unitCube3 := by
    intro k hk v hv; rcases hv with ⟨z, ⟨hz1, _⟩, rfl⟩
    apply closedBall_subset_unitCube3 hu
    dsimp only; rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hz_le : ‖z‖ ≤ ((k + 1 : ℕ) : ℝ) / N3 * r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz1
    have hfrac : ((k + 1 : ℕ) : ℝ) / (N3 : ℝ) ≤ 1 := (div_le_one (by unfold N3; norm_num)).mpr (by exact_mod_cast hk)
    exact le_trans hz_le (mul_le_of_le_one_left hr_pos.le hfrac)
  have hsh3_disj : Set.PairwiseDisjoint (↑(Finset.range N3) : Set ℕ) sh3 := by
    intro i _ j _ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
    rintro v ⟨z1, ⟨h1b, h1a⟩, rfl⟩ ⟨z2, ⟨h2b, h2a⟩, heq⟩
    have hz : z1 = z2 := add_left_cancel heq.symm; subst hz
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at h1a h1b h2a h2b
    rcases lt_or_gt_of_ne hne with hij | hji
    · have : ((i + 1 : ℕ) : ℝ) / N3 * r ≤ (j : ℝ) / N3 * r := by
        have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        gcongr
      linarith
    · have : ((j + 1 : ℕ) : ℝ) / N3 * r ≤ (i : ℝ) / N3 * r := by
        have : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
        gcongr
      linarith
  have hvol_sh3 : ∀ k < N3, (unifCube3 (sh3 k)).toReal =
      (4 * Real.pi / 3) * ((((k + 1 : ℕ) : ℝ) / N3 * r) ^ 3 - ((k : ℝ) / N3 * r) ^ 3) := by
    intro k hk; unfold unifCube3
    rw [Measure.restrict_apply (hsh3_meas k), Set.inter_eq_left.mpr (hsh3_sub k hk)]
    dsimp only [sh3]
    have himg : (fun z => u + z) '' shell3D ((k : ℝ) / N3 * r) (((k + 1 : ℕ) : ℝ) / N3 * r) =
        (fun z => (-u) + z) ⁻¹' shell3D ((k : ℝ) / N3 * r) (((k + 1 : ℕ) : ℝ) / N3 * r) := by
      ext w; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨z, hz, h⟩ => by rw [← h]; simpa [add_assoc] using hz,
        fun hw => ⟨-u + w, hw, by abel⟩⟩
    rw [himg, measure_preimage_add, volume_shell3D (by unfold N3; positivity) (by
      have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      gcongr)]
    rw [ENNReal.toReal_ofReal (by
      have : ((k : ℝ) / N3 * r) ^ 3 ≤ (((k + 1 : ℕ) : ℝ) / N3 * r) ^ 3 :=
        pow_le_pow_left₀ (by unfold N3; positivity) (by
          have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
          gcongr) 3
      positivity [Real.pi_pos, sub_nonneg.mpr this])]
  let g3v (v : Point3) : ℝ :=
    ∫ Q'', isoInd3 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v Q''))) i0 i1 i2 ∂piCube3 ((n - 3) + 1)
  have hg3v_int : Integrable g3v unifCube3 := integrable_piCube3_succ hint_u
  have hsum_v : (∑ i ∈ Finset.range N3, ∫ v in sh3 i, g3v v ∂unifCube3) ≤ ∫ v, g3v v ∂unifCube3 := by
    rw [← MeasureTheory.integral_biUnion_finset (Finset.range N3) (fun i _ => hsh3_meas i) hsh3_disj
      (fun i _ => hg3v_int.integrableOn)]
    exact MeasureTheory.setIntegral_le_integral hg3v_int (Filter.Eventually.of_forall fun v =>
      MeasureTheory.integral_nonneg fun Q'' => by unfold isoInd3; split_ifs <;> norm_num)
  refine le_trans ?_ hsum_v
  dsimp only [val3]; rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i hi
  have hi_lt : i < N3 := Finset.mem_range.mp hi
  have hfrac_i : ((i + 1 : ℕ) : ℝ) / (N3 : ℝ) ≤ 1 := (div_le_one (by unfold N3; norm_num)).mpr (by exact_mod_cast hi_lt)
  have hv_lb : ∀ v ∈ sh3 i,
      ∑ j ∈ Finset.range N3,
        k3FacReal i j * ((4 * Real.pi / 3) * ((((j + 1 : ℕ) : ℝ) / N3 * r) ^ 3 - ((j : ℝ) / N3 * r) ^ 3)) *
          (1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3) ≤
      g3v v := by
    intro v hv
    rcases hv with ⟨zv, ⟨hzv_b, hzv_a⟩, rfl⟩
    have hdv_hi : dist u (u + zv) ≤ ((i + 1 : ℕ) : ℝ) / N3 * r := by
      rw [dist_self_add_right]; simpa [Metric.mem_closedBall, dist_zero_right] using hzv_b
    have hdv_lo : (i : ℝ) / N3 * r < dist u (u + zv) := by
      rw [dist_self_add_right]; simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hzv_a
    have hdv_le_r : dist u (u + zv) ≤ r := le_trans hdv_hi (mul_le_of_le_one_left hr_pos.le hfrac_i)
    have hint_v : Integrable (fun Q'' : Fin ((n - 3) + 1) → Point3 =>
        isoInd3 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons (u + zv) Q''))) i0 i1 i2)
        (piCube3 ((n - 3) + 1)) := by
      have hcons_m := (measurable_fin_cons (m := (n - 3) + 1 + 1) u).comp (measurable_fin_cons (m := (n - 3) + 1) (u + zv))
      exact Integrable.mono' (integrable_const (1 : ℝ))
        (hI3_m.comp ((MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm).measurable.comp hcons_m)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun Q'' => by unfold isoInd3; split_ifs <;> norm_num)
    dsimp only [g3v]; rw [integral_piCube3_succ hint_v]
    let g3w (w : Point3) : ℝ :=
      ∫ rest, isoInd3 r (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm
        (Fin.cons u (Fin.cons (u + zv) (Fin.cons w rest)))) i0 i1 i2 ∂piCube3 (n - 3)
    have hg3w_int : Integrable g3w unifCube3 := integrable_piCube3_succ hint_v
    have hsum_w : (∑ j ∈ Finset.range N3, ∫ w in sh3 j, g3w w ∂unifCube3) ≤ ∫ w, g3w w ∂unifCube3 := by
      rw [← MeasureTheory.integral_biUnion_finset (Finset.range N3) (fun j _ => hsh3_meas j) hsh3_disj
        (fun j _ => hg3w_int.integrableOn)]
      exact MeasureTheory.setIntegral_le_integral hg3w_int (Filter.Eventually.of_forall fun w =>
        MeasureTheory.integral_nonneg fun rest => by unfold isoInd3; split_ifs <;> norm_num)
    refine le_trans ?_ hsum_w
    apply Finset.sum_le_sum; intro j hj
    have hj_lt : j < N3 := Finset.mem_range.mp hj
    have hfrac_j : ((j + 1 : ℕ) : ℝ) / (N3 : ℝ) ≤ 1 := (div_le_one (by unfold N3; norm_num)).mpr (by exact_mod_cast hj_lt)
    set p3 : ℝ := (1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3)
    have hbase_nn : 0 ≤ 1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ) := by
      have hv2i := hV2_le (((i + 1 : ℕ) : ℝ) / N3) ⟨by positivity, hfrac_i⟩
      have hv2j := hV2_le (((j + 1 : ℕ) : ℝ) / N3) ⟨by positivity, hfrac_j⟩
      have hn150 : (150 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hcoeff : V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1 ≤ 14 := by linarith
      have : (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ) ≤ 14 * 9 / 150 := by
        rw [div_le_iff₀ hn_pos]; nlinarith [ht3_le, hcoeff, hn150, pow_nonneg (by linarith : 0 ≤ t) 3]
      linarith
    have hp3_nn : 0 ≤ p3 := pow_nonneg hbase_nn (n - 3)
    have hw_lb : ∀ w ∈ sh3 j, (if dist (u + zv) w ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) * p3 ≤ g3w w := by
      intro w hw
      rcases hw with ⟨zw, ⟨hzw_b, _⟩, rfl⟩
      have hdw_hi : dist u (u + zw) ≤ ((j + 1 : ℕ) : ℝ) / N3 * r := by
        rw [dist_self_add_right]; simpa [Metric.mem_closedBall, dist_zero_right] using hzw_b
      exact iso_k3_rest_ge hn ht0 ht1 hr_pos hr3 eN (fun _ => rfl) hi_lt hj_lt hdv_hi hdw_hi
    have hrest_eq : (∫ w in sh3 j, (if dist (u + zv) w ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) * p3 ∂unifCube3) =
        (∫ w in sh3 j, (if dist (u + zv) w ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2)) * p3 := by
      unfold unifCube3
      rw [Measure.restrict_restrict (hsh3_meas j), Set.inter_eq_left.mpr (hsh3_sub j hj_lt),
          MeasureTheory.integral_mul_const]
    have hangle := integral_shell_k3_weight_ge hr_pos hi_lt hj_lt hdv_lo hdv_hi
    have hmul := mul_le_mul_of_nonneg_right hangle hp3_nn
    rw [← hrest_eq] at hmul
    refine le_trans hmul ?_
    have hmd : MeasurableSet {w : Point3 | dist (u + zv) w ≤ r} :=
      measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const
    have hint_w : IntegrableOn (fun w : Point3 => (if dist (u + zv) w ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) * p3)
        (sh3 j) unifCube3 :=
      Integrable.mono' (integrableOn_const (measure_ne_top _ _) (C := p3))
        ((Measurable.ite hmd measurable_const measurable_const).mul_const p3).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_of_nonneg (mul_nonneg (by split_ifs <;> norm_num) hp3_nn)]
          split_ifs <;> nlinarith)
    exact MeasureTheory.setIntegral_mono_on hint_w hg3w_int.integrableOn (hsh3_meas j) hw_lb
  have hconst_v : (16 * Real.pi ^ 2 * t ^ 6 / ((n : ℝ) ^ 2)) * ∑ j ∈ Finset.range N3, (isoK3F3 n t) i j =
      ∫ _ in sh3 i, (∑ j ∈ Finset.range N3,
        k3FacReal i j * ((4 * Real.pi / 3) * ((((j + 1 : ℕ) : ℝ) / N3 * r) ^ 3 - ((j : ℝ) / N3 * r) ^ 3)) *
          (1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3)) ∂unifCube3 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol_sh3 i hi_lt,
        Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold isoK3F3
    have hscal := iso_k3_shell_scal hn_pos hr3 i j
    set tail := k3FacReal i j *
      (1 - (V2 (((i + 1 : ℕ) : ℝ) / (N3 : ℝ)) + V2 (((j + 1 : ℕ) : ℝ) / (N3 : ℝ)) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3)
    have hL : (16 * Real.pi ^ 2 * t ^ 6 / ((n : ℝ) ^ 2)) *
        (((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((j + 1) ^ 3 - j ^ 3 : ℕ) : ℝ)) / (9 * (N3 : ℝ) ^ 6) *
          k3FacReal i j *
          (1 - (V2 (((i + 1 : ℕ) : ℝ) / (N3 : ℝ)) + V2 (((j + 1 : ℕ) : ℝ) / (N3 : ℝ)) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3)) =
        ((16 * Real.pi ^ 2 * t ^ 6 / ((n : ℝ) ^ 2)) *
          (((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((j + 1) ^ 3 - j ^ 3 : ℕ) : ℝ)) / (9 * (N3 : ℝ) ^ 6))) * tail := by
      dsimp only [tail]; ring
    have hR : (4 * Real.pi / 3 * ((((i + 1 : ℕ) : ℝ) / (N3 : ℝ) * r) ^ 3 - ((i : ℝ) / (N3 : ℝ) * r) ^ 3)) *
        (k3FacReal i j * (4 * Real.pi / 3 * ((((j + 1 : ℕ) : ℝ) / (N3 : ℝ) * r) ^ 3 - ((j : ℝ) / (N3 : ℝ) * r) ^ 3)) *
          (1 - (V2 (((i + 1 : ℕ) : ℝ) / (N3 : ℝ)) + V2 (((j + 1 : ℕ) : ℝ) / (N3 : ℝ)) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3)) =
        ((4 * Real.pi / 3 * ((((i + 1 : ℕ) : ℝ) / (N3 : ℝ) * r) ^ 3 - ((i : ℝ) / (N3 : ℝ) * r) ^ 3)) *
          (4 * Real.pi / 3 * ((((j + 1 : ℕ) : ℝ) / (N3 : ℝ) * r) ^ 3 - ((j : ℝ) / (N3 : ℝ) * r) ^ 3))) * tail := by
      dsimp only [tail]; ring
    rw [hL, hR, hscal]
  rw [hconst_v]
  exact MeasureTheory.setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
    hg3v_int.integrableOn (hsh3_meas i) hv_lb

theorem expect_compCount_iso_ge {n : ℕ} (hn : 150 ≤ n) {t : ℝ}
    (ht0 : (43 : ℝ) / 50 ≤ t) (ht1 : t ≤ (103 : ℝ) / 50) :
    let α : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
    let r : ℝ := t / α
    let pIn : ℝ := (1 - 2 * r) ^ 3
    ((1 - V1 * t ^ 3 / (n : ℝ)) ^ (n - 1) +
      (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * pIn * (2 * Real.pi * t ^ 3 *
        ∑ i ∈ Finset.range Nt,
          ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
            (1 - V2 (((i + 1 : ℕ) : ℝ) / (Nt : ℝ)) * t ^ 3 / (n : ℝ)) ^ (n - 2)) +
      ((((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) * pIn * (16 * Real.pi ^ 2 * t ^ 6 *
        ∑ i ∈ Finset.range N3, ∑ d ∈ Finset.range (N3 - i),
          let j := i + d
          let sym : ℝ := if i = j then 1 else 2
          let w12 : ℝ := sym * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((j + 1) ^ 3 - j ^ 3 : ℕ) : ℝ)) /
            (9 * (N3 : ℝ) ^ 6)
          w12 * k3FacReal i j *
            (1 - (V2 (((i + 1 : ℕ) : ℝ) / (N3 : ℝ)) + V2 (((j + 1 : ℕ) : ℝ) / (N3 : ℝ)) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3))) -
      1 / (n : ℝ) ≤
      ∫ P, ((compCount P (t / (n : ℝ) ^ (1 / 3 : ℝ)) : ℝ) - 1) / (n : ℝ) ∂piCube3 n := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set α : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hn_pos _
  have hα3 : α ^ 3 = (n : ℝ) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  set r : ℝ := t / α
  have hr_pos : 0 < r := div_pos (by linarith) hα_pos
  have hr3 : r ^ 3 = t ^ 3 / (n : ℝ) := by dsimp only [r]; rw [div_pow, hα3]
  have hr_le : 2 * r ≤ 1 := by
    have hα_ge : (5 : ℝ) ≤ α := by
      have h125 : (125 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 125 ≤ n)
      have hpow : (5 : ℝ) ^ 3 ≤ α ^ 3 := by linarith [hα3]
      nlinarith [sq_nonneg (α - 5)]
    dsimp only [r]; rw [mul_div_assoc', div_le_iff₀ hα_pos]; linarith
  have hV2_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, V2 s ≤ 9 := by
    intro s hs; unfold V2; have hpi := Real.pi_lt_d20
    have h1 : 4 / 3 + s - s ^ 3 / 12 ≤ 7 / 3 := by nlinarith [hs.1, hs.2, pow_nonneg hs.1 3]
    nlinarith [Real.pi_pos]
  have hV1_ge : 4 ≤ V1 := by unfold V1; linarith [Real.pi_gt_d20]
  have ht3_le : t ^ 3 ≤ 9 := by
    have : t ^ 3 ≤ ((103 : ℝ) / 50) ^ 3 := pow_le_pow_left₀ (by linarith) ht1 3
    norm_num at this; linarith
  have hint_I1 : ∀ i : Fin n, Integrable (fun P => isoInd1 r P i) (piCube3 n) := by
    intro i
    have hms : MeasurableSet {P : Fin n → Point3 | ∀ k : Fin n, k ≠ i → r < dist (P i) (P k)} := by
      have : {P : Fin n → Point3 | ∀ k : Fin n, k ≠ i → r < dist (P i) (P k)} =
          ⋂ k : Fin n, if k = i then Set.univ else (fun P : Fin n → Point3 => dist (P i) (P k)) ⁻¹' Ioi r := by
        ext P; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine forall_congr' fun k => ?_; by_cases hk : k = i <;> simp [hk]
      rw [this]; exact MeasurableSet.iInter fun k => by
        split_ifs
        · exact MeasurableSet.univ
        · exact measurableSet_Ioi.preimage ((continuous_apply i).dist (continuous_apply k)).measurable
    exact Integrable.mono' (integrable_const (1 : ℝ))
      (Measurable.ite hms measurable_const measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun P => by unfold isoInd1; split_ifs <;> norm_num)
  have hint_I2 : ∀ i j : Fin n, Integrable (fun P => isoInd2 r P i j) (piCube3 n) := by
    intro i j
    by_cases hij : i = j
    · have : (fun P => isoInd2 r P i j) = fun _ => 0 := by ext P; simp [isoInd2, hij]
      rw [this]; exact integrable_const 0
    · have hms1 : MeasurableSet {P : Fin n → Point3 | dist (P i) (P j) ≤ r} :=
        measurableSet_le ((continuous_apply i).dist (continuous_apply j)).measurable measurable_const
      have hms2 : MeasurableSet {P : Fin n → Point3 | ∀ k : Fin n, k ≠ i → k ≠ j → r < dist (P i) (P k) ∧ r < dist (P j) (P k)} := by
        have : {P : Fin n → Point3 | ∀ k : Fin n, k ≠ i → k ≠ j → r < dist (P i) (P k) ∧ r < dist (P j) (P k)} =
            ⋂ k : Fin n, if k = i ∨ k = j then Set.univ else
              ((fun P : Fin n → Point3 => dist (P i) (P k)) ⁻¹' Ioi r) ∩
              ((fun P : Fin n → Point3 => dist (P j) (P k)) ⁻¹' Ioi r) := by
          ext P; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          refine forall_congr' fun k => ?_
          by_cases hk : k = i ∨ k = j
          · simp only [hk, ↓reduceIte, Set.mem_univ, iff_true]; rintro h1 h2; rcases hk with rfl | rfl <;> contradiction
          · push Not at hk; simp [hk]
        rw [this]; exact MeasurableSet.iInter fun k => by
          split_ifs
          · exact MeasurableSet.univ
          · exact (measurableSet_Ioi.preimage ((continuous_apply i).dist (continuous_apply k)).measurable).inter
              (measurableSet_Ioi.preimage ((continuous_apply j).dist (continuous_apply k)).measurable)
      have hms : MeasurableSet {P : Fin n → Point3 | i ≠ j ∧ dist (P i) (P j) ≤ r ∧
          ∀ k : Fin n, k ≠ i → k ≠ j → r < dist (P i) (P k) ∧ r < dist (P j) (P k)} := by
        have : {P : Fin n → Point3 | i ≠ j ∧ dist (P i) (P j) ≤ r ∧
            ∀ k : Fin n, k ≠ i → k ≠ j → r < dist (P i) (P k) ∧ r < dist (P j) (P k)} =
            {P | dist (P i) (P j) ≤ r} ∩ {P | ∀ k : Fin n, k ≠ i → k ≠ j → r < dist (P i) (P k) ∧ r < dist (P j) (P k)} := by
          ext P; simp [hij]
        rw [this]; exact hms1.inter hms2
      exact Integrable.mono' (integrable_const (1 : ℝ))
        (Measurable.ite hms measurable_const measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun P => by unfold isoInd2; split_ifs <;> norm_num)
  have hint_I3 : ∀ i j l : Fin n, Integrable (fun P => isoInd3 r P i j l) (piCube3 n) := by
    intro i j l
    by_cases hne : i ≠ j ∧ i ≠ l ∧ j ≠ l
    · have hms1 : MeasurableSet {P : Fin n → Point3 | dist (P i) (P j) ≤ r} :=
        measurableSet_le ((continuous_apply i).dist (continuous_apply j)).measurable measurable_const
      have hms2 : MeasurableSet {P : Fin n → Point3 | dist (P i) (P l) ≤ r} :=
        measurableSet_le ((continuous_apply i).dist (continuous_apply l)).measurable measurable_const
      have hms3 : MeasurableSet {P : Fin n → Point3 | ∀ m : Fin n, m ≠ i → m ≠ j → m ≠ l →
          r < dist (P i) (P m) ∧ r < dist (P j) (P m) ∧ r < dist (P l) (P m)} := by
        have : {P : Fin n → Point3 | ∀ m : Fin n, m ≠ i → m ≠ j → m ≠ l →
            r < dist (P i) (P m) ∧ r < dist (P j) (P m) ∧ r < dist (P l) (P m)} =
            ⋂ m : Fin n, if m = i ∨ m = j ∨ m = l then Set.univ else
              ((fun P : Fin n → Point3 => dist (P i) (P m)) ⁻¹' Ioi r) ∩
              ((fun P : Fin n → Point3 => dist (P j) (P m)) ⁻¹' Ioi r) ∩
              ((fun P : Fin n → Point3 => dist (P l) (P m)) ⁻¹' Ioi r) := by
          ext P; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          refine forall_congr' fun m => ?_
          by_cases hm : m = i ∨ m = j ∨ m = l
          · simp only [hm, ↓reduceIte, Set.mem_univ, iff_true]; rintro h1 h2 h3; rcases hm with rfl | rfl | rfl <;> contradiction
          · push Not at hm; simp [hm, and_assoc]
        rw [this]; exact MeasurableSet.iInter fun m => by
          split_ifs
          · exact MeasurableSet.univ
          · exact ((measurableSet_Ioi.preimage ((continuous_apply i).dist (continuous_apply m)).measurable).inter
              (measurableSet_Ioi.preimage ((continuous_apply j).dist (continuous_apply m)).measurable)).inter
              (measurableSet_Ioi.preimage ((continuous_apply l).dist (continuous_apply m)).measurable)
      have hms_jl : MeasurableSet {P : Fin n → Point3 | dist (P j) (P l) ≤ r} :=
        measurableSet_le ((continuous_apply j).dist (continuous_apply l)).measurable measurable_const
      have hms : MeasurableSet {P : Fin n → Point3 | i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
          dist (P i) (P j) ≤ r ∧ dist (P i) (P l) ≤ r ∧
          ∀ m : Fin n, m ≠ i → m ≠ j → m ≠ l → r < dist (P i) (P m) ∧ r < dist (P j) (P m) ∧ r < dist (P l) (P m)} := by
        have : {P : Fin n → Point3 | i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
            dist (P i) (P j) ≤ r ∧ dist (P i) (P l) ≤ r ∧
            ∀ m : Fin n, m ≠ i → m ≠ j → m ≠ l → r < dist (P i) (P m) ∧ r < dist (P j) (P m) ∧ r < dist (P l) (P m)} =
            {P | dist (P i) (P j) ≤ r} ∩ ({P | dist (P i) (P l) ≤ r} ∩
            {P | ∀ m : Fin n, m ≠ i → m ≠ j → m ≠ l → r < dist (P i) (P m) ∧ r < dist (P j) (P m) ∧ r < dist (P l) (P m)}) := by
          ext P; simp [hne.1, hne.2.1, hne.2.2]
        rw [this]; exact hms1.inter (hms2.inter hms3)
      exact Integrable.mono' (integrable_const (1 : ℝ))
        (Measurable.ite hms (Measurable.ite hms_jl measurable_const measurable_const) measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun P => by unfold isoInd3; split_ifs <;> norm_num)
    · have : (fun P => isoInd3 r P i j l) = fun _ => 0 := by
        ext P; unfold isoInd3; rw [ite_eq_right]; intro h; exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hne
      rw [this]; exact integrable_const 0
  have hint_cc : Integrable (fun P : Fin n → Point3 => ((compCount P r : ℝ) - 1) / (n : ℝ)) (piCube3 n) := by
    have hmeas := (measurable_compCount_div (n := n) α).comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Fin n → Point3 => t))
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun P => ?_)
    have hcc_ge1 : 1 ≤ compCount P r := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact Fintype.card_pos_iff.mpr ⟨(geoGraph P r).connectedComponentMk ⟨0, by omega⟩⟩
    have hcc_le_n : compCount P r ≤ n := by
      unfold compCount
      have hsurj : Function.Surjective (geoGraph P r).connectedComponentMk := fun C => C.exists_rep
      simpa [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj
    have h1 : (1 : ℝ) ≤ (compCount P r : ℝ) := by exact_mod_cast hcc_ge1
    have h2 : (compCount P r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcc_le_n
    rw [Real.norm_of_nonneg (div_nonneg (by linarith) hn_pos.le), div_le_one hn_pos]; linarith
  have hpw_iso : ∀ P : Fin n → Point3,
      ((∑ i : Fin n, isoInd1 r P i) + (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, isoInd2 r P i j) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, isoInd3 r P i j l)) / (n : ℝ) - 1 / (n : ℝ) ≤
      ((compCount P r : ℝ) - 1) / (n : ℝ) := by
    intro P
    have h := compCount_ge_isolated123 P r
    have h1 : (∑ i : Fin n, isoInd1 r P i) + (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, isoInd2 r P i j) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, isoInd3 r P i j l) ≤ (compCount P r : ℝ) := h
    have hdiv := div_le_div_of_nonneg_right (sub_le_sub_right h1 1) hn_pos.le
    simpa [sub_div] using hdiv
  have hint_sum1 : Integrable (fun P => ∑ i : Fin n, isoInd1 r P i) (piCube3 n) :=
    integrable_finset_sum_fun Finset.univ fun i _ => hint_I1 i
  have hint_sum2 : Integrable (fun P => ∑ i : Fin n, ∑ j : Fin n, isoInd2 r P i j) (piCube3 n) :=
    integrable_finset_sum_fun Finset.univ fun i _ => integrable_finset_sum_fun Finset.univ fun j _ => hint_I2 i j
  have hint_sum3 : Integrable (fun P => ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, isoInd3 r P i j l) (piCube3 n) :=
    integrable_finset_sum_fun Finset.univ fun i _ => integrable_finset_sum_fun Finset.univ fun j _ =>
      integrable_finset_sum_fun Finset.univ fun l _ => hint_I3 i j l
  have hint_sum2m : Integrable (fun P : Fin n → Point3 => (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, isoInd2 r P i j) (piCube3 n) :=
    hint_sum2.const_mul (1 / 2 : ℝ)
  have hint_sum12 : Integrable (fun P : Fin n → Point3 =>
      (∑ i : Fin n, isoInd1 r P i) + (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, isoInd2 r P i j) (piCube3 n) :=
    hint_sum1.add hint_sum2m
  have hint_sum123 : Integrable (fun P : Fin n → Point3 =>
      (∑ i : Fin n, isoInd1 r P i) + (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, isoInd2 r P i j) +
        ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, isoInd3 r P i j l) (piCube3 n) :=
    hint_sum12.add hint_sum3
  have hint_div : Integrable (fun P : Fin n → Point3 =>
      ((∑ i : Fin n, isoInd1 r P i) + (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, isoInd2 r P i j) +
        ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, isoInd3 r P i j l) / (n : ℝ)) (piCube3 n) :=
    hint_sum123.div_const (n : ℝ)
  have hint_lhs : Integrable (fun P : Fin n → Point3 =>
      ((∑ i : Fin n, isoInd1 r P i) + (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, isoInd2 r P i j) +
        ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, isoInd3 r P i j l) / (n : ℝ) - 1 / (n : ℝ)) (piCube3 n) :=
    hint_div.sub (integrable_const (1 / (n : ℝ)))
  have hmono := MeasureTheory.integral_mono hint_lhs hint_cc hpw_iso
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  set i2 : Fin n := ⟨2, by omega⟩
  have hE1_ge := iso_k1_expect_ge hn ht0 ht1 hint_I1
  have hE2_ge := iso_k2_expect_ge hn ht0 ht1 hint_I2
  have hE3_ge := iso_k3_expect_ge hn ht0 ht1 hint_I3
  have hsym1 : ∀ i : Fin n, (∫ P, isoInd1 r P i ∂piCube3 n) = ∫ P, isoInd1 r P i0 ∂piCube3 n := by
    intro i; rw [← integral_piCube3_perm (Equiv.swap i0 i) (fun P => isoInd1 r P i0)]
    congr 1; funext P; unfold isoInd1
    have hiff : (∀ k : Fin n, k ≠ i0 → r < dist (P (Equiv.swap i0 i i0)) (P (Equiv.swap i0 i k))) ↔
        (∀ k : Fin n, k ≠ i → r < dist (P i) (P k)) := by
      rw [Equiv.swap_apply_left]
      constructor
      · intro h k hki
        have := h (Equiv.swap i0 i k) (fun he => hki (by have := congrArg (Equiv.swap i0 i) he; simpa using this))
        simpa using this
      · intro h k hk0
        exact h (Equiv.swap i0 i k) (fun he => hk0 (by have := congrArg (Equiv.swap i0 i) he; simpa using this))
    simp only [hiff]
  have hsym2 : ∀ i j : Fin n, i ≠ j → (∫ P, isoInd2 r P i j ∂piCube3 n) = ∫ P, isoInd2 r P i0 i1 ∂piCube3 n := by
    intro i j hij
    have hne : ∃ l : Fin n, l ≠ i ∧ l ≠ j := by
      obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({i, j} : Finset (Fin n))) (t := Finset.univ)
        (by rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]; omega)
      exact ⟨l, fun h => hl (by simp [h]), fun h => hl (by simp [h])⟩
    obtain ⟨l, hli, hlj⟩ := hne
    obtain ⟨σ, hσ0, hσ1, _⟩ := exists_perm_map3 (by omega) i j l hij hli.symm hlj.symm
    have hσ0' : σ i0 = i := hσ0
    have hσ1' : σ i1 = j := hσ1
    rw [← integral_piCube3_perm σ (fun P => isoInd2 r P i0 i1)]
    congr 1; funext P; unfold isoInd2; dsimp only
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have hiff : (∀ k : Fin n, k ≠ i0 → k ≠ i1 → r < dist (P (σ i0)) (P (σ k)) ∧ r < dist (P (σ i1)) (P (σ k))) ↔
        (∀ k : Fin n, k ≠ i → k ≠ j → r < dist (P i) (P k) ∧ r < dist (P j) (P k)) := by
      rw [hσ0', hσ1']
      constructor
      · intro h k hki hkj
        have := h (σ.symm k) (fun he => hki (by rw [← hσ0', ← he, Equiv.apply_symm_apply]))
          (fun he => hkj (by rw [← hσ1', ← he, Equiv.apply_symm_apply]))
        simpa using this
      · intro h k hk0 hk1
        exact h (σ k) (fun he => hk0 (σ.injective (he.trans hσ0'.symm)))
          (fun he => hk1 (σ.injective (he.trans hσ1'.symm)))
    by_cases hc : dist (P i) (P j) ≤ r ∧ ∀ k : Fin n, k ≠ i → k ≠ j → r < dist (P i) (P k) ∧ r < dist (P j) (P k)
    · trans (1 : ℝ)
      · exact ite_eq_left_iff.mpr fun h => absurd ⟨hij, hc.1, hc.2⟩ h
      · exact (ite_eq_left_iff.mpr fun h => absurd ⟨h01, by rw [hσ0', hσ1']; exact hc.1, hiff.mpr hc.2⟩ h).symm
    · trans (0 : ℝ)
      · exact ite_eq_right_iff.mpr fun h => absurd ⟨h.2.1, h.2.2⟩ hc
      · exact (ite_eq_right_iff.mpr fun h => absurd ⟨by have h1 := h.2.1; rwa [hσ0', hσ1'] at h1, hiff.mp h.2.2⟩ hc).symm
  have hsym3 : ∀ i j l : Fin n, i ≠ j → i ≠ l → j ≠ l →
      (∫ P, isoInd3 r P i j l ∂piCube3 n) = ∫ P, isoInd3 r P i0 i1 i2 ∂piCube3 n := by
    intro i j l hij hil hjl
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_map3 (by omega) i j l hij hil hjl
    have hσ0' : σ i0 = i := hσ0
    have hσ1' : σ i1 = j := hσ1
    have hσ2' : σ i2 = l := hσ2
    rw [← integral_piCube3_perm σ (fun P => isoInd3 r P i0 i1 i2)]
    congr 1; funext P; unfold isoInd3; dsimp only
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
    have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
    have hiff : (∀ m : Fin n, m ≠ i0 → m ≠ i1 → m ≠ i2 →
        r < dist (P (σ i0)) (P (σ m)) ∧ r < dist (P (σ i1)) (P (σ m)) ∧ r < dist (P (σ i2)) (P (σ m))) ↔
        (∀ m : Fin n, m ≠ i → m ≠ j → m ≠ l → r < dist (P i) (P m) ∧ r < dist (P j) (P m) ∧ r < dist (P l) (P m)) := by
      rw [hσ0', hσ1', hσ2']
      constructor
      · intro h m hmi hmj hml
        have := h (σ.symm m) (fun he => hmi (by rw [← hσ0', ← he, Equiv.apply_symm_apply]))
          (fun he => hmj (by rw [← hσ1', ← he, Equiv.apply_symm_apply]))
          (fun he => hml (by rw [← hσ2', ← he, Equiv.apply_symm_apply]))
        simpa using this
      · intro h m hm0 hm1 hm2
        exact h (σ m) (fun he => hm0 (σ.injective (he.trans hσ0'.symm)))
          (fun he => hm1 (σ.injective (he.trans hσ1'.symm)))
          (fun he => hm2 (σ.injective (he.trans hσ2'.symm)))
    by_cases hc : dist (P i) (P j) ≤ r ∧ dist (P i) (P l) ≤ r ∧
        ∀ m : Fin n, m ≠ i → m ≠ j → m ≠ l → r < dist (P i) (P m) ∧ r < dist (P j) (P m) ∧ r < dist (P l) (P m)
    · trans (if dist (P j) (P l) ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2)
      · exact ite_eq_left_iff.mpr fun h => absurd ⟨hij, hil, hjl, hc.1, hc.2.1, hc.2.2⟩ h
      · symm
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨h01, h02, h12, by rw [hσ0', hσ1']; exact hc.1, by rw [hσ0', hσ2']; exact hc.2.1, hiff.mpr hc.2.2⟩ h]
        simp only [hσ1', hσ2']
    · trans (0 : ℝ)
      · exact ite_eq_right_iff.mpr fun h => absurd ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩ hc
      · exact (ite_eq_right_iff.mpr fun h => absurd ⟨by have h1 := h.2.2.2.1; rwa [hσ0', hσ1'] at h1,
          by have h2 := h.2.2.2.2.1; rwa [hσ0', hσ2'] at h2, hiff.mp h.2.2.2.2.2⟩ hc).symm
  have hS1 : (∫ P, ∑ i : Fin n, isoInd1 r P i ∂piCube3 n) = (n : ℝ) * ∫ P, isoInd1 r P i0 ∂piCube3 n := by
    rw [integral_finset_sum_fun Finset.univ fun i _ => hint_I1 i]
    simp_rw [hsym1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS2 : (∫ P, ∑ i : Fin n, ∑ j : Fin n, isoInd2 r P i j ∂piCube3 n) =
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * ∫ P, isoInd2 r P i0 i1 ∂piCube3 n := by
    rw [integral_finset_sum_fun Finset.univ fun i _ => integrable_finset_sum_fun Finset.univ fun j _ => hint_I2 i j]
    have h1 : ∀ i : Fin n, (∫ P, ∑ j : Fin n, isoInd2 r P i j ∂piCube3 n) = ((n - 1 : ℕ) : ℝ) * ∫ P, isoInd2 r P i0 i1 ∂piCube3 n := by
      intro i; rw [integral_finset_sum_fun Finset.univ fun j _ => hint_I2 i j]
      have : (∑ j : Fin n, ∫ P, isoInd2 r P i j ∂piCube3 n) = ∑ j ∈ Finset.univ.erase i, ∫ P, isoInd2 r P i0 i1 ∂piCube3 n := by
        rw [← Finset.sum_subset (Finset.erase_subset i Finset.univ)]
        · exact Finset.sum_congr rfl fun j hj => hsym2 i j (Finset.ne_of_mem_erase hj).symm
        · intro j _ hnot; simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_ne_iff] at hnot
          subst hnot; simp [isoInd2]
      rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hS3 : (∫ P, ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, isoInd3 r P i j l ∂piCube3 n) =
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * ∫ P, isoInd3 r P i0 i1 i2 ∂piCube3 n := by
    rw [integral_finset_sum_fun Finset.univ fun i _ => integrable_finset_sum_fun Finset.univ fun j _ =>
      integrable_finset_sum_fun Finset.univ fun l _ => hint_I3 i j l]
    have h1 : ∀ i : Fin n, (∫ P, ∑ j : Fin n, ∑ l : Fin n, isoInd3 r P i j l ∂piCube3 n) =
        (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * ∫ P, isoInd3 r P i0 i1 i2 ∂piCube3 n := by
      intro i; rw [integral_finset_sum_fun Finset.univ fun j _ => integrable_finset_sum_fun Finset.univ fun l _ => hint_I3 i j l]
      have h2 : ∀ j : Fin n, i ≠ j → (∫ P, ∑ l : Fin n, isoInd3 r P i j l ∂piCube3 n) =
          ((n - 2 : ℕ) : ℝ) * ∫ P, isoInd3 r P i0 i1 i2 ∂piCube3 n := by
        intro j hij; rw [integral_finset_sum_fun Finset.univ fun l _ => hint_I3 i j l]
        have : (∑ l : Fin n, ∫ P, isoInd3 r P i j l ∂piCube3 n) =
            ∑ l ∈ (Finset.univ.erase i).erase j, ∫ P, isoInd3 r P i0 i1 i2 ∂piCube3 n := by
          rw [← Finset.sum_subset (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))]
          · refine Finset.sum_congr rfl fun l hl => ?_
            have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
            have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            exact hsym3 i j l hij hli.symm hlj.symm
          · intro l _ hnot
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_ne_iff] at hnot
            by_cases hlj : l = j
            · subst hlj; simp [isoInd3]
            · have hli := hnot hlj; subst hli; simp [isoInd3]
        rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact congrArg (fun k : ℕ => (k : ℝ) * _) (by omega)
      have h3 : (∑ j : Fin n, ∫ P, ∑ l : Fin n, isoInd3 r P i j l ∂piCube3 n) =
          ∑ j ∈ Finset.univ.erase i, ((n - 2 : ℕ) : ℝ) * ∫ P, isoInd3 r P i0 i1 i2 ∂piCube3 n := by
        rw [← Finset.sum_subset (Finset.erase_subset i Finset.univ)]
        · exact Finset.sum_congr rfl fun j hj => h2 j (Finset.ne_of_mem_erase hj).symm
        · intro j _ hnot; simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_ne_iff] at hnot
          subst hnot; simp [isoInd3]
      rw [h3, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [MeasureTheory.integral_sub hint_div (integrable_const (1 / (n : ℝ))),
      MeasureTheory.integral_div,
      MeasureTheory.integral_add hint_sum12 hint_sum3,
      MeasureTheory.integral_add hint_sum1 hint_sum2m,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul, hS1, hS2, hS3] at hmono
  have h1_step : (1 - V1 * t ^ 3 / (n : ℝ)) ^ (n - 1) ≤ (n : ℝ) * (∫ P, isoInd1 r P i0 ∂piCube3 n) / (n : ℝ) := by
    rw [mul_div_cancel_left₀ _ hn_pos.ne']; exact hE1_ge
  have h2_step : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (1 - 2 * r) ^ 3 * (2 * Real.pi * t ^ 3 *
      ∑ i ∈ Finset.range Nt,
        ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
          (1 - V2 (((i + 1 : ℕ) : ℝ) / (Nt : ℝ)) * t ^ 3 / (n : ℝ)) ^ (n - 2)) ≤
      (1 / 2 : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ∫ P, isoInd2 r P i0 i1 ∂piCube3 n) / (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hE2_ge (by positivity : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / 2)
    have hEqL : ((n - 1 : ℕ) : ℝ) / 2 * ((1 - 2 * r) ^ 3 * (4 * Real.pi * t ^ 3 / (n : ℝ) *
        ∑ i ∈ Finset.range Nt, ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
          (1 - V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ)) ^ (n - 2))) =
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (1 - 2 * r) ^ 3 * (2 * Real.pi * t ^ 3 *
        ∑ i ∈ Finset.range Nt, ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
          (1 - V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ)) ^ (n - 2)) := by
      field_simp [hn_pos.ne']; ring
    have hEqR : ((n - 1 : ℕ) : ℝ) / 2 * (∫ P, isoInd2 r P i0 i1 ∂piCube3 n) =
        (1 / 2 : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ∫ P, isoInd2 r P i0 i1 ∂piCube3 n) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  rw [iso_k3_tri_eq_sq]
  have h3_step : ((((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) * (1 - 2 * r) ^ 3 *
      (16 * Real.pi ^ 2 * t ^ 6 *
        ∑ i ∈ Finset.range N3, ∑ j ∈ Finset.range N3, isoK3F3 n t i j) ≤
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ∫ P, isoInd3 r P i0 i1 i2 ∂piCube3 n) / (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hE3_ge (by positivity : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))
    have hEqL : ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) *
        ((1 - 2 * r) ^ 3 * (16 * Real.pi ^ 2 * t ^ 6 / (n : ℝ) ^ 2 *
          ∑ i ∈ Finset.range N3, ∑ j ∈ Finset.range N3, isoK3F3 n t i j)) =
        ((((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) / (n : ℝ) ^ 2) * (1 - 2 * r) ^ 3 *
        (16 * Real.pi ^ 2 * t ^ 6 *
          ∑ i ∈ Finset.range N3, ∑ j ∈ Finset.range N3, isoK3F3 n t i j) := by
      field_simp [hn_pos.ne']
    have hEqR : ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * (∫ P, isoInd3 r P i0 i1 i2 ∂piCube3 n) =
        ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ∫ P, isoInd3 r P i0 i1 i2 ∂piCube3 n) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hsplit_div : ((n : ℝ) * (∫ P, isoInd1 r P i0 ∂piCube3 n) +
      (1 / 2 : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ∫ P, isoInd2 r P i0 i1 ∂piCube3 n) +
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ∫ P, isoInd3 r P i0 i1 i2 ∂piCube3 n) / (n : ℝ) =
      (n : ℝ) * (∫ P, isoInd1 r P i0 ∂piCube3 n) / (n : ℝ) +
      (1 / 2 : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ∫ P, isoInd2 r P i0 i1 ∂piCube3 n) / (n : ℝ) +
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ∫ P, isoInd3 r P i0 i1 i2 ∂piCube3 n) / (n : ℝ) := by
    rw [add_div, add_div]
  linarith

lemma tendsto_finset_sum_fun {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private noncomputable def gIsoN (n : ℕ) (t : ℝ) : ℝ :=
  let α : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  let r : ℝ := t / α
  let pIn : ℝ := (1 - 2 * r) ^ 3
  ((1 - V1 * t ^ 3 / (n : ℝ)) ^ (n - 1) +
    (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * pIn * (2 * Real.pi * t ^ 3 *
      ∑ i ∈ Finset.range Nt,
        ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
          (1 - V2 (((i + 1 : ℕ) : ℝ) / (Nt : ℝ)) * t ^ 3 / (n : ℝ)) ^ (n - 2)) +
    ((((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) * pIn * (16 * Real.pi ^ 2 * t ^ 6 *
      ∑ i ∈ Finset.range N3, ∑ d ∈ Finset.range (N3 - i),
        let j := i + d
        let sym : ℝ := if i = j then 1 else 2
        let w12 : ℝ := sym * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((j + 1) ^ 3 - j ^ 3 : ℕ) : ℝ)) /
          (9 * (N3 : ℝ) ^ 6)
        w12 * k3FacReal i j *
          (1 - (V2 (((i + 1 : ℕ) : ℝ) / (N3 : ℝ)) + V2 (((j + 1 : ℕ) : ℝ) / (N3 : ℝ)) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3))) -
    1 / (n : ℝ)

private lemma norm_gIsoN_le {n : ℕ} (hn : 150 ≤ n) {t : ℝ}
    (ht0 : (43 : ℝ) / 50 ≤ t) (ht1 : t ≤ (103 : ℝ) / 50) :
    ‖gIsoN n t‖ ≤ 1 + 2 * Real.pi * ((103 : ℝ) / 50) ^ 3 +
      16 * Real.pi ^ 2 * ((103 : ℝ) / 50) ^ 6 * ((N3 : ℝ) ^ 2) + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_nn : 0 ≤ t := by linarith
  have hV2_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, V2 s ≤ 9 := by
    intro s hs; unfold V2; have hpi := Real.pi_lt_d20
    have h1 : 4 / 3 + s - s ^ 3 / 12 ≤ 7 / 3 := by nlinarith [hs.1, hs.2, pow_nonneg hs.1 3]
    nlinarith [Real.pi_pos]
  have hV1_ge : 4 ≤ V1 := by unfold V1; linarith [Real.pi_gt_d20]
  have ht3_le : t ^ 3 ≤ 9 := by
    have : t ^ 3 ≤ ((103 : ℝ) / 50) ^ 3 := pow_le_pow_left₀ ht_nn ht1 3
    norm_num at this; linarith
  have hα_ge : (5 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h125 : (125 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 125 ≤ n)
    have hα_nn : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hn_pos.le _
    have h3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hfac : ((n : ℝ) ^ (1 / 3 : ℝ) - 5) * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 + 5 * (n : ℝ) ^ (1 / 3 : ℝ) + 25) =
        ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 - 125 := by ring
    nlinarith [hfac, sq_nonneg ((n : ℝ) ^ (1 / 3 : ℝ)), hα_nn, h3, h125]
  have hpIn_bd : 0 ≤ (1 - 2 * (t / (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 ∧
      (1 - 2 * (t / (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 ≤ 1 := by
    have hr_nn : 0 ≤ t / (n : ℝ) ^ (1 / 3 : ℝ) := div_nonneg ht_nn (by linarith)
    have hr_le : 2 * (t / (n : ℝ) ^ (1 / 3 : ℝ)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by linarith)]; linarith
    exact ⟨pow_nonneg (by linarith) 3, pow_le_one₀ (by linarith) (by linarith)⟩
  have h1_bd : 0 ≤ (1 - V1 * t ^ 3 / (n : ℝ)) ^ (n - 1) ∧ (1 - V1 * t ^ 3 / (n : ℝ)) ^ (n - 1) ≤ 1 := by
    have hV1_le : V1 ≤ 5 := by unfold V1; linarith [Real.pi_lt_d20]
    have hV1_nn : 0 ≤ V1 := by unfold V1; positivity [Real.pi_pos]
    have hn150 : (150 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt1 : V1 * t ^ 3 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; nlinarith [ht3_le, hV1_le, hn150]
    exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith [div_nonneg (mul_nonneg hV1_nn (pow_nonneg ht_nn 3)) hn_pos.le])⟩
  have h2_bd : 0 ≤ (∑ i ∈ Finset.range Nt,
      ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
        (1 - V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ)) ^ (n - 2)) ∧
      (∑ i ∈ Finset.range Nt,
      ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
        (1 - V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ)) ^ (n - 2)) ≤ 1 := by
    have hterm : ∀ i ∈ Finset.range Nt,
        0 ≤ (1 - V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ)) ^ (n - 2) ∧
        (1 - V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ)) ^ (n - 2) ≤ 1 := by
      intro i hi
      have hf : ((i + 1 : ℕ) : ℝ) / Nt ≤ 1 := (div_le_one (by unfold Nt; norm_num)).mpr (by exact_mod_cast Finset.mem_range.mp hi)
      have hv9 := hV2_le _ ⟨by positivity, hf⟩
      have hv0 : 0 ≤ V2 (((i + 1 : ℕ) : ℝ) / Nt) := le_trans (by linarith) (V2_ge_V1 (by positivity) hf)
      have hn150 : (150 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlt1 : V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; nlinarith [ht3_le, hv9, hn150]
      exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith [div_nonneg (mul_nonneg hv0 (pow_nonneg ht_nn 3)) hn_pos.le])⟩
    refine ⟨Finset.sum_nonneg fun i hi => mul_nonneg (by positivity) (hterm i hi).1, ?_⟩
    calc _ ≤ ∑ i ∈ Finset.range Nt, ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) * 1 :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hterm i hi).2 (by positivity)
      _ ≤ ∑ _ ∈ Finset.range Nt, (1 : ℝ) / (Nt : ℝ) := by
          have htele : (∑ i ∈ Finset.range Nt, ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ))) = (Nt : ℝ) ^ 3 := by
            have hnat : ∑ i ∈ Finset.range Nt, ((i + 1) ^ 3 - i ^ 3) = Nt ^ 3 := by
              have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((i + 1) ^ 3 - i ^ 3) = m ^ 3 := by
                intro m; induction m with
                | zero => simp
                | succ k ih =>
                  rw [Finset.sum_range_succ, ih]
                  exact Nat.add_sub_of_le (Nat.pow_le_pow_left (Nat.le_succ k) 3)
              exact h Nt
            exact_mod_cast hnat
          simp only [mul_one]; rw [← Finset.sum_div, htele]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel (by unfold Nt; norm_num)]
          rw [div_le_one (by unfold Nt; positivity)]; unfold Nt; norm_num
      _ = 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel (by unfold Nt; norm_num)]
  have h3_bd : 0 ≤ (∑ i ∈ Finset.range N3, ∑ d ∈ Finset.range (N3 - i),
      (if i = i + d then (1 : ℝ) else 2) * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) /
        (9 * (N3 : ℝ) ^ 6) * k3FacReal i (i + d) *
        (1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3)) ∧
      (∑ i ∈ Finset.range N3, ∑ d ∈ Finset.range (N3 - i),
      (if i = i + d then (1 : ℝ) else 2) * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) /
        (9 * (N3 : ℝ) ^ 6) * k3FacReal i (i + d) *
        (1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3)) ≤ (N3 : ℝ) ^ 2 := by
    have hterm : ∀ i ∈ Finset.range N3, ∀ d ∈ Finset.range (N3 - i),
        0 ≤ (if i = i + d then (1 : ℝ) else 2) * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) /
          (9 * (N3 : ℝ) ^ 6) * k3FacReal i (i + d) *
          (1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3) ∧
        (if i = i + d then (1 : ℝ) else 2) * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) /
          (9 * (N3 : ℝ) ^ 6) * k3FacReal i (i + d) *
          (1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3) ≤ 1 := by
      intro i hi d hd
      have hi_lt : i < N3 := Finset.mem_range.mp hi
      have hd_lt : d < N3 - i := Finset.mem_range.mp hd
      have hj_lt : i + d < N3 := by omega
      have hfi : ((i + 1 : ℕ) : ℝ) / N3 ≤ 1 := (div_le_one (by unfold N3; norm_num)).mpr (by exact_mod_cast hi_lt)
      have hfj : ((i + d + 1 : ℕ) : ℝ) / N3 ≤ 1 := (div_le_one (by unfold N3; norm_num)).mpr (by exact_mod_cast hj_lt)
      have hfac_bd : 0 ≤ k3FacReal i (i + d) ∧ k3FacReal i (i + d) ≤ 1 := by
        unfold k3FacReal; split_ifs with h0 hge
        · norm_num
        · have hd_pos : (0 : ℝ) < 2 * ((i + 1 : ℕ) : ℝ) * ((i + d + 1 : ℕ) : ℝ) := by positivity
          have hmin_le : min (((i * i + (i + d) * (i + d) - N3 * N3 : ℕ) : ℝ)) (2 * ((i + 1 : ℕ) : ℝ) * ((i + d + 1 : ℕ) : ℝ)) ≤
              2 * ((i + 1 : ℕ) : ℝ) * ((i + d + 1 : ℕ) : ℝ) := min_le_right _ _
          exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
        · have hi0 : 0 < i := by omega
          have hj0 : 0 < i + d := by omega
          have hd_pos : (0 : ℝ) < 2 * (i : ℝ) * ((i + d : ℕ) : ℝ) := by positivity
          have hmin_le : min (((N3 * N3 - (i * i + (i + d) * (i + d)) : ℕ) : ℝ)) (2 * (i : ℝ) * ((i + d : ℕ) : ℝ)) ≤
              2 * (i : ℝ) * ((i + d : ℕ) : ℝ) := min_le_right _ _
          have hmin_nn : 0 ≤ min (((N3 * N3 - (i * i + (i + d) * (i + d)) : ℕ) : ℝ)) (2 * (i : ℝ) * ((i + d : ℕ) : ℝ)) :=
            le_min (Nat.cast_nonneg _) hd_pos.le
          exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
      have hp_bd : 0 ≤ (1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3) ∧
          (1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3) ≤ 1 := by
        have hv2i := hV2_le _ ⟨by positivity, hfi⟩
        have hv2j := hV2_le _ ⟨by positivity, hfj⟩
        have hcv_nn : 0 ≤ V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1 := by
          linarith [V2_ge_V1 (by positivity) hfi, V2_ge_V1 (by positivity) hfj]
        have hn150 : (150 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlt1 : (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]; nlinarith [ht3_le, hv2i, hv2j, hV1_ge, hn150]
        exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith [div_nonneg (mul_nonneg hcv_nn (pow_nonneg ht_nn 3)) hn_pos.le])⟩
      have hsym_bd : (0 : ℝ) ≤ (if i = i + d then 1 else 2) ∧ (if i = i + d then (1 : ℝ) else 2) ≤ 2 := by
        split_ifs <;> norm_num
      have hw1 : (((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) ≤ (N3 : ℝ) ^ 3 := by
        have : (i + 1) ^ 3 - i ^ 3 ≤ N3 ^ 3 := le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_left hi_lt 3)
        exact_mod_cast this
      have hw2 : (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ) ≤ (N3 : ℝ) ^ 3 := by
        have : (i + d + 1) ^ 3 - (i + d) ^ 3 ≤ N3 ^ 3 := le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_left hj_lt 3)
        exact_mod_cast this
      have hw_le1 : (if i = i + d then (1 : ℝ) else 2) *
          ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) / (9 * (N3 : ℝ) ^ 6) ≤ 1 := by
        rw [div_le_one (by unfold N3; positivity)]
        have hprod : ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) ≤ (N3 : ℝ) ^ 6 := by
          have hmul := mul_le_mul hw1 hw2 (Nat.cast_nonneg _) (by positivity)
          have heq : (N3 : ℝ) ^ 3 * (N3 : ℝ) ^ 3 = (N3 : ℝ) ^ 6 := by ring
          rwa [heq] at hmul
        nlinarith [hsym_bd.2, show (0 : ℝ) ≤ (N3 : ℝ) ^ 6 by positivity]
      exact ⟨mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hsym_bd.1 (by positivity)) (by positivity)) hfac_bd.1) hp_bd.1,
        le_trans (mul_le_of_le_one_left hp_bd.1 (le_trans (mul_le_of_le_one_left hfac_bd.1 hw_le1) hfac_bd.2)) hp_bd.2⟩
    refine ⟨Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun d hd => (hterm i hi d hd).1, ?_⟩
    calc _ ≤ ∑ i ∈ Finset.range N3, ∑ _d ∈ Finset.range (N3 - i), (1 : ℝ) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun d hd => (hterm i hi d hd).2
      _ ≤ ∑ _i ∈ Finset.range N3, (N3 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          exact_mod_cast Nat.sub_le N3 i
      _ = (N3 : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
  unfold gIsoN
  have hr1 : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (Nat.sub_le n 1))
  have hr2 : ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos hn_pos 2), sq]
    exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le n 1)) (Nat.cast_le.mpr (Nat.sub_le n 2)) (Nat.cast_nonneg _) hn_pos.le
  have h1n : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have ht3_r1 : t ^ 3 ≤ ((103 : ℝ) / 50) ^ 3 := pow_le_pow_left₀ ht_nn ht1 3
  have ht6_r1 : t ^ 6 ≤ ((103 : ℝ) / 50) ^ 6 := pow_le_pow_left₀ ht_nn ht1 6
  rw [Real.norm_eq_abs, abs_le]
  have hterm2_nn : 0 ≤ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (1 - 2 * (t / (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 *
      (2 * Real.pi * t ^ 3 * ∑ i ∈ Finset.range Nt, ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
        (1 - V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ)) ^ (n - 2)) :=
    mul_nonneg (mul_nonneg (by positivity) hpIn_bd.1) (mul_nonneg (mul_nonneg (by positivity [Real.pi_pos]) (pow_nonneg ht_nn 3)) h2_bd.1)
  have hterm2_le : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (1 - 2 * (t / (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 *
      (2 * Real.pi * t ^ 3 * ∑ i ∈ Finset.range Nt, ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
        (1 - V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ)) ^ (n - 2)) ≤ 2 * Real.pi * ((103 : ℝ) / 50) ^ 3 := by
    have ha : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (1 - 2 * (t / (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 ≤ 1 :=
      le_trans (mul_le_of_le_one_left hpIn_bd.1 hr1) hpIn_bd.2
    have h2pi_t3_nn : 0 ≤ 2 * Real.pi * t ^ 3 := mul_nonneg (by positivity [Real.pi_pos]) (pow_nonneg ht_nn 3)
    have hb : 2 * Real.pi * t ^ 3 * (∑ i ∈ Finset.range Nt, ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
        (1 - V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ)) ^ (n - 2)) ≤ 2 * Real.pi * ((103 : ℝ) / 50) ^ 3 :=
      le_trans (mul_le_of_le_one_right h2pi_t3_nn h2_bd.2) (mul_le_mul_of_nonneg_left ht3_r1 (by positivity [Real.pi_pos]))
    exact le_trans (mul_le_of_le_one_left (mul_nonneg h2pi_t3_nn h2_bd.1) ha) hb
  have hterm3_nn : 0 ≤ ((((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) / (n : ℝ) ^ 2) * (1 - 2 * (t / (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 *
      (16 * Real.pi ^ 2 * t ^ 6 * ∑ i ∈ Finset.range N3, ∑ d ∈ Finset.range (N3 - i),
        (if i = i + d then (1 : ℝ) else 2) * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) /
          (9 * (N3 : ℝ) ^ 6) * k3FacReal i (i + d) *
          (1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3)) :=
    mul_nonneg (mul_nonneg (by positivity) hpIn_bd.1) (mul_nonneg (mul_nonneg (by positivity [Real.pi_pos]) (pow_nonneg ht_nn 6)) h3_bd.1)
  have hterm3_le : ((((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) / (n : ℝ) ^ 2) * (1 - 2 * (t / (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 *
      (16 * Real.pi ^ 2 * t ^ 6 * ∑ i ∈ Finset.range N3, ∑ d ∈ Finset.range (N3 - i),
        (if i = i + d then (1 : ℝ) else 2) * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) /
          (9 * (N3 : ℝ) ^ 6) * k3FacReal i (i + d) *
          (1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3)) ≤
      16 * Real.pi ^ 2 * ((103 : ℝ) / 50) ^ 6 * (N3 : ℝ) ^ 2 := by
    have ha : ((((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) / (n : ℝ) ^ 2) * (1 - 2 * (t / (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 ≤ 1 :=
      le_trans (mul_le_of_le_one_left hpIn_bd.1 hr2) hpIn_bd.2
    have h16_nn : 0 ≤ 16 * Real.pi ^ 2 * t ^ 6 := mul_nonneg (by positivity [Real.pi_pos]) (pow_nonneg ht_nn 6)
    have h16_le : 16 * Real.pi ^ 2 * t ^ 6 ≤ 16 * Real.pi ^ 2 * ((103 : ℝ) / 50) ^ 6 :=
      mul_le_mul_of_nonneg_left ht6_r1 (by positivity [Real.pi_pos])
    have hb : 16 * Real.pi ^ 2 * t ^ 6 * (∑ i ∈ Finset.range N3, ∑ d ∈ Finset.range (N3 - i),
        (if i = i + d then (1 : ℝ) else 2) * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) /
          (9 * (N3 : ℝ) ^ 6) * k3FacReal i (i + d) *
          (1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3)) ≤
        16 * Real.pi ^ 2 * ((103 : ℝ) / 50) ^ 6 * (N3 : ℝ) ^ 2 :=
      mul_le_mul h16_le h3_bd.2 h3_bd.1 (by positivity [Real.pi_pos])
    exact le_trans (mul_le_of_le_one_left (mul_nonneg h16_nn h3_bd.1) ha) hb
  constructor
  · have : 0 ≤ 2 * Real.pi * ((103 : ℝ) / 50) ^ 3 := by positivity [Real.pi_pos]
    have : 0 ≤ 16 * Real.pi ^ 2 * ((103 : ℝ) / 50) ^ 6 * (N3 : ℝ) ^ 2 := by positivity [Real.pi_pos]
    linarith [h1_bd.1, hterm2_nn, hterm3_nn, h1n]
  · have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith [h1_bd.2, hterm2_le, hterm3_le]

theorem isolated_liminf_ge :
    ∃ G : ℕ → ℝ,
      (∀ n : ℕ, 150 ≤ n →
        G n ≤ (∫ P, (∫ t in ((43 : ℝ) / 50)..((103 : ℝ) / 50),
          ((compCount P (t / (n : ℝ) ^ (1 / 3 : ℝ)) : ℝ) - 1) / (n : ℝ)) ∂piCube3 n)) ∧
      Tendsto G atTop (nhds (∫ r in ((43 : ℝ) / 50)..((103 : ℝ) / 50),
        (Real.exp (-V1 * r ^ 3) + k2Discretized r + k3Discretized r))) := by
  refine ⟨fun n => ∫ t in ((43 : ℝ) / 50)..((103 : ℝ) / 50), gIsoN n t, ?_, ?_⟩
  ·
    intro n hn
    have hR01 : ((43 : ℝ) / 50) ≤ (103 : ℝ) / 50 := by norm_num
    set α : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let μI : Measure ℝ := volume.restrict (Set.Ioc ((43 : ℝ) / 50) ((103 : ℝ) / 50))
    have : IsFiniteMeasure μI := by
      constructor; rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have hint_prod : Integrable (Function.uncurry fun (P : Fin n → Point3) (t : ℝ) => ((compCount P (t / α) : ℝ) - 1) / (n : ℝ))
        ((piCube3 n).prod μI) := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) (measurable_compCount_div α).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q => ?_)
      have hcc_ge1 : 1 ≤ compCount q.1 (q.2 / α) := by
        have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        exact Fintype.card_pos_iff.mpr ⟨(geoGraph q.1 (q.2 / α)).connectedComponentMk ⟨0, by omega⟩⟩
      have hcc_le_n : compCount q.1 (q.2 / α) ≤ n := by
        unfold compCount
        have hsurj : Function.Surjective (geoGraph q.1 (q.2 / α)).connectedComponentMk := fun C => C.exists_rep
        simpa [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj
      have h1 : (1 : ℝ) ≤ (compCount q.1 (q.2 / α) : ℝ) := by exact_mod_cast hcc_ge1
      have h2 : (compCount q.1 (q.2 / α) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcc_le_n
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (div_nonneg (by linarith) hn_pos.le), div_le_one hn_pos]; linarith
    have hswap := MeasureTheory.integral_integral_swap hint_prod
    have hrhs_eq : (∫ P, (∫ t in ((43 : ℝ) / 50)..((103 : ℝ) / 50), ((compCount P (t / α) : ℝ) - 1) / (n : ℝ)) ∂piCube3 n) =
        ∫ t in ((43 : ℝ) / 50)..((103 : ℝ) / 50), (∫ P, ((compCount P (t / α) : ℝ) - 1) / (n : ℝ) ∂piCube3 n) := by
      simp_rw [intervalIntegral.integral_of_le hR01]; exact hswap
    rw [hrhs_eq]
    have hcont_g : Continuous (gIsoN n) := by unfold gIsoN; fun_prop
    have hint_t : IntervalIntegrable (fun t : ℝ => ∫ P, ((compCount P (t / α) : ℝ) - 1) / (n : ℝ) ∂piCube3 n) volume ((43 : ℝ) / 50) ((103 : ℝ) / 50) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR01]
      exact hint_prod.integral_prod_right
    exact intervalIntegral.integral_mono_on hR01 (hcont_g.intervalIntegrable _ _) hint_t
      (fun t ht => expect_compCount_iso_ge hn ht.1 ht.2)
  ·
    have hR01 : ((43 : ℝ) / 50) ≤ (103 : ℝ) / 50 := by norm_num
    simp_rw [intervalIntegral.integral_of_le hR01]
    let M : ℝ := 1 + 2 * Real.pi * ((103 : ℝ) / 50) ^ 3 +
      16 * Real.pi ^ 2 * ((103 : ℝ) / 50) ^ 6 * ((N3 : ℝ) ^ 2) + 1
    have hlim_shift : Tendsto (fun k : ℕ => ∫ t in Set.Ioc ((43 : ℝ) / 50) ((103 : ℝ) / 50), gIsoN (k + 150) t) atTop
        (nhds (∫ r in Set.Ioc ((43 : ℝ) / 50) ((103 : ℝ) / 50), (Real.exp (-V1 * r ^ 3) + k2Discretized r + k3Discretized r))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_ ?_ ?_ ?_
      · intro k; exact (by unfold gIsoN; fun_prop : Continuous (gIsoN (k + 150))).aestronglyMeasurable
      · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      · intro k
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact norm_gIsoN_le (by omega) ht.1.le ht.2
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht_nn : 0 ≤ t := by linarith [ht.1]
        have hV1_nn : 0 ≤ V1 := by unfold V1; positivity [Real.pi_pos]
        have hshift := tendsto_add_atTop_nat 150
        have h1_lim : Tendsto (fun n : ℕ => (1 - V1 * t ^ 3 / (n : ℝ)) ^ (n - 1)) atTop (nhds (Real.exp (-V1 * t ^ 3))) := by
          simpa [neg_mul] using tendsto_one_sub_div_pow_exp (c := V1 * t ^ 3) (mul_nonneg hV1_nn (pow_nonneg ht_nn 3)) 1
        have hinv_lim : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
          tendsto_one_div_atTop_nhds_zero_nat
        have hr1_lim : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
          have heq : ∀ᶠ n : ℕ in atTop, ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
            filter_upwards [Filter.eventually_ge_atTop 1] with n hn
            rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (nhds (1 - 0)) :=
            tendsto_const_nhds.sub hinv_lim
          simpa using h0.congr' (heq.mono fun _ h => h.symm)
        have hr2_lim : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) atTop (nhds 1) := by
          have h2_lim : Tendsto (fun n : ℕ => ((n - 2 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
            have heq : ∀ᶠ n : ℕ in atTop, ((n - 2 : ℕ) : ℝ) / (n : ℝ) = 1 - 2 * (1 / (n : ℝ)) := by
              filter_upwards [Filter.eventually_ge_atTop 2] with n hn
              rw [Nat.cast_sub hn, Nat.cast_ofNat, sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]; ring
            have h0 : Tendsto (fun n : ℕ => (1 : ℝ) - 2 * (1 / (n : ℝ))) atTop (nhds (1 - 2 * 0)) :=
              tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_lim)
            simpa using h0.congr' (heq.mono fun _ h => h.symm)
          have hmul : Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (((n - 2 : ℕ) : ℝ) / (n : ℝ))) atTop (nhds (1 * 1)) :=
            hr1_lim.mul h2_lim
          simpa [div_mul_div_comm, sq] using hmul
        have hpIn_lim : Tendsto (fun n : ℕ => (1 - 2 * (t / (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3) atTop (nhds 1) := by
          have hpow_lim : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
            (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
          have hdiv : Tendsto (fun n : ℕ => t / (n : ℝ) ^ (1 / 3 : ℝ)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop hpow_lim
          have h1 : Tendsto (fun n : ℕ => (1 - 2 * (t / (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3) atTop (nhds ((1 - 2 * 0) ^ 3)) :=
            (tendsto_const_nhds.sub (tendsto_const_nhds.mul hdiv)).pow 3
          simpa using h1
        have h2_lim : Tendsto (fun n : ℕ =>
            (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (1 - 2 * (t / (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 *
              (2 * Real.pi * t ^ 3 * ∑ i ∈ Finset.range Nt,
                ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
                  (1 - V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ)) ^ (n - 2))) atTop (nhds (k2Discretized t)) := by
          have hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range Nt,
              ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
                (1 - V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3 / (n : ℝ)) ^ (n - 2)) atTop
              (nhds (∑ i ∈ Finset.range Nt,
                ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
                  Real.exp (-V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3))) := by
            apply tendsto_finset_sum_fun; intro i hi
            have hf : ((i + 1 : ℕ) : ℝ) / Nt ≤ 1 := (div_le_one (by unfold Nt; norm_num)).mpr (by exact_mod_cast Finset.mem_range.mp hi)
            have hv0 : 0 ≤ V2 (((i + 1 : ℕ) : ℝ) / Nt) := le_trans hV1_nn (V2_ge_V1 (by positivity) hf)
            have := tendsto_one_sub_div_pow_exp (c := V2 (((i + 1 : ℕ) : ℝ) / Nt) * t ^ 3) (mul_nonneg hv0 (pow_nonneg ht_nn 3)) 2
            exact tendsto_const_nhds.mul (by simpa [neg_mul] using this)
          have hall := (hr1_lim.mul hpIn_lim).mul ((tendsto_const_nhds (x := 2 * Real.pi * t ^ 3)).mul hsum)
          simpa [k2Discretized] using hall
        have h3_lim : Tendsto (fun n : ℕ =>
            ((((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) / (n : ℝ) ^ 2) * (1 - 2 * (t / (n : ℝ) ^ (1 / 3 : ℝ))) ^ 3 *
              (16 * Real.pi ^ 2 * t ^ 6 * ∑ i ∈ Finset.range N3, ∑ d ∈ Finset.range (N3 - i),
                (if i = i + d then (1 : ℝ) else 2) * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) /
                  (9 * (N3 : ℝ) ^ 6) * k3FacReal i (i + d) *
                  (1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3))) atTop
            (nhds (k3Discretized t)) := by
          have hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range N3, ∑ d ∈ Finset.range (N3 - i),
              (if i = i + d then (1 : ℝ) else 2) * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) /
                (9 * (N3 : ℝ) ^ 6) * k3FacReal i (i + d) *
                (1 - (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3 / (n : ℝ)) ^ (n - 3)) atTop
              (nhds (∑ i ∈ Finset.range N3, ∑ d ∈ Finset.range (N3 - i),
                (if i = i + d then (1 : ℝ) else 2) * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) /
                  (9 * (N3 : ℝ) ^ 6) * k3FacReal i (i + d) *
                  Real.exp (-(V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3))) := by
            apply tendsto_finset_sum_fun; intro i hi
            apply tendsto_finset_sum_fun; intro d hd
            have hi_lt : i < N3 := Finset.mem_range.mp hi
            have hd_lt : d < N3 - i := Finset.mem_range.mp hd
            have hj_lt : i + d < N3 := by omega
            have hfi : ((i + 1 : ℕ) : ℝ) / N3 ≤ 1 := (div_le_one (by unfold N3; norm_num)).mpr (by exact_mod_cast hi_lt)
            have hfj : ((i + d + 1 : ℕ) : ℝ) / N3 ≤ 1 := (div_le_one (by unfold N3; norm_num)).mpr (by exact_mod_cast hj_lt)
            have hcv_nn : 0 ≤ V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1 := by
              linarith [V2_ge_V1 (by positivity) hfi, V2_ge_V1 (by positivity) hfj, hV1_nn]
            have := tendsto_one_sub_div_pow_exp
              (c := (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * t ^ 3)
              (mul_nonneg hcv_nn (pow_nonneg ht_nn 3)) 3
            exact tendsto_const_nhds.mul (by convert this using 2; ring)
          have hall := (hr2_lim.mul hpIn_lim).mul ((tendsto_const_nhds (x := 16 * Real.pi ^ 2 * t ^ 6)).mul hsum)
          simpa [k3Discretized] using hall
        have htot : Tendsto (fun n : ℕ => gIsoN n t) atTop
            (nhds (Real.exp (-V1 * t ^ 3) + k2Discretized t + k3Discretized t - 0)) :=
          ((h1_lim.add h2_lim).add h3_lim).sub hinv_lim
        simpa [Function.comp_def, sub_zero] using htot.comp hshift
    exact (tendsto_add_atTop_iff_nat 150).mp hlim_shift

end Poisson109b
