module

public import Poisson109b.Defs
public import Poisson109b.GridBound
public import Poisson109b.Kruskal
public import Poisson109b.Volumes3D
public import Poisson109b.BypassBoxes
public import Poisson109b.CertSound
public import Poisson109b.RadialCap
public import Poisson109b.IsoExpect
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

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  have heq : (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by ext t; simp
  rw [heq]; exact IntervalIntegrable.sum s hf

private lemma intervalIntegral_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s' hxs ih =>
    simp_rw [Finset.sum_insert hxs]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s'))
          (intervalIntegrable_finset_sum_fun s' fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]


theorem integral_emptyLune_no4Bypass_le {m : ℕ} {u v : Point3} (huv : u ≠ v)
    (hu : u ∈ innerCube3 (dist u v)) (hv : v ∈ innerCube3 (dist u v)) :
    (∫ rest : Fin m → Point3,
      (if (∀ k : Fin m, dist u (rest k) < dist u v → ¬ dist v (rest k) < dist u v) ∧
          (∀ k l : Fin m, ¬ (dist u (rest k) < dist u v ∧ dist (rest k) (rest l) < dist u v ∧ dist (rest l) v < dist u v))
       then (1 : ℝ) else 0) ∂piCube3 m) ≤
      ∑ σ : Fin 4 → Fin 3,
        (∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1) *
          (1 - (cL + ((∑ s : Fin 4, if σ s = 2 then (2 : ℝ) else 1) * v4R)) * dist u v ^ 3) ^ m := by
  set d := dist u v
  have hd_pos : 0 < d := dist_pos.mpr huv
  obtain ⟨A, B, hAB_meas, hAB_vol, hAB_lune, hAB_disj, hAB_sec, hAB_ball, hAB_4cyc⟩ :=
    exists_bypass_sectors u v huv
  have hL_meas : MeasurableSet (openLune u v) := measurableSet_ball.inter measurableSet_ball
  have hL_sub : openLune u v ⊆ unitCube3 :=
    Set.Subset.trans Set.inter_subset_left (ball_subset_unitCube3 hu)
  have hA_sub : ∀ s, A s ⊆ unitCube3 := fun s => Set.Subset.trans (hAB_ball s).1 (ball_subset_unitCube3 hu)
  have hB_sub : ∀ s, B s ⊆ unitCube3 := fun s => Set.Subset.trans (hAB_ball s).2 (ball_subset_unitCube3 hv)
  let indEmpty (S : Set Point3) (rest : Fin m → Point3) : ℝ :=
    if ∀ k : Fin m, rest k ∉ S then 1 else 0
  let Ssec (s : Fin 4) (t : Fin 3) : Set Point3 :=
    match t.1 with
    | 0 => A s
    | 1 => B s
    | _ => A s ∪ B s
  have hpw : ∀ rest : Fin m → Point3,
      (if (∀ k : Fin m, dist u (rest k) < d → ¬ dist v (rest k) < d) ∧
          (∀ k l : Fin m, ¬ (dist u (rest k) < d ∧ dist (rest k) (rest l) < d ∧ dist (rest l) v < d))
       then (1 : ℝ) else 0) ≤
      ∑ σ : Fin 4 → Fin 3,
        (∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1) *
          indEmpty (openLune u v ∪ ⋃ s : Fin 4, Ssec s (σ s)) rest := by
    intro rest
    have hexpand :
        indEmpty (openLune u v) rest *
          ∏ s : Fin 4, (indEmpty (A s) rest + indEmpty (B s) rest - indEmpty (A s ∪ B s) rest) =
        ∑ σ : Fin 4 → Fin 3,
          (∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1) *
            indEmpty (openLune u v ∪ ⋃ s : Fin 4, Ssec s (σ s)) rest := by
      have hfactor : ∀ s : Fin 4,
          indEmpty (A s) rest + indEmpty (B s) rest - indEmpty (A s ∪ B s) rest =
          ∑ t : Fin 3, (if t = 2 then (-1 : ℝ) else 1) * indEmpty (Ssec s t) rest := by
        intro s; rw [Fin.sum_univ_three]; dsimp only [Ssec]; simp; ring
      simp_rw [hfactor]
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.prod_mul_distrib]
      have hprod_ind : indEmpty (openLune u v) rest * ∏ s : Fin 4, indEmpty (Ssec s (σ s)) rest =
          indEmpty (openLune u v ∪ ⋃ s : Fin 4, Ssec s (σ s)) rest := by
        dsimp only [indEmpty]
        by_cases hL : ∀ k : Fin m, rest k ∉ openLune u v
        · have h1 : (if ∀ k : Fin m, rest k ∉ openLune u v then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h => absurd hL h
          rw [h1, one_mul]
          split_ifs with hall
          · exact Finset.prod_eq_one fun s _ => by
              split_ifs <;> first | rfl | (exfalso; exact ‹¬ _› fun k hk => hall k (Or.inr (Set.mem_iUnion.mpr ⟨s, hk⟩)))
          · have : ∃ s0 : Fin 4, ¬ ∀ k : Fin m, rest k ∉ Ssec s0 (σ s0) := by
              by_contra h; push Not at h
              exact hall fun k hk => hk.elim (hL k) fun h2 => by
                simp only [Set.mem_iUnion] at h2; obtain ⟨s, hs⟩ := h2; exact h s k hs
            obtain ⟨s0, hs0⟩ := this
            apply Finset.prod_eq_zero (Finset.mem_univ s0)
            exact ite_eq_right_iff.mpr fun h => absurd h hs0
        · have h1 : (if ∀ k : Fin m, rest k ∉ openLune u v then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h => absurd h hL
          rw [h1, zero_mul]
          split_ifs with hall
          · exact absurd (fun k hk => hall k (Or.inl hk)) hL
          · rfl
      rw [← mul_assoc, mul_comm (indEmpty (openLune u v) rest), mul_assoc, hprod_ind]
    rw [← hexpand]
    by_cases hcond : (∀ k : Fin m, dist u (rest k) < d → ¬ dist v (rest k) < d) ∧
        (∀ k l : Fin m, ¬ (dist u (rest k) < d ∧ dist (rest k) (rest l) < d ∧ dist (rest l) v < d))
    · rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
      have hL : indEmpty (openLune u v) rest = 1 := by
        have hL0 : ∀ k : Fin m, rest k ∉ openLune u v := fun k hk =>
          hcond.1 k (by simpa [dist_comm] using Metric.mem_ball.mp hk.1)
            (by simpa [dist_comm] using Metric.mem_ball.mp hk.2)
        exact ite_eq_left_iff.mpr fun h => absurd hL0 h
      have hsec1 : ∀ s : Fin 4, indEmpty (A s) rest + indEmpty (B s) rest - indEmpty (A s ∪ B s) rest = 1 := by
        intro s
        have hnot_both : ¬ ((∃ k : Fin m, rest k ∈ A s) ∧ (∃ l : Fin m, rest l ∈ B s)) := by
          rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
          exact hcond.2 k l (hAB_4cyc s (rest k) hk (rest l) hl)
        dsimp only [indEmpty]
        by_cases hA : ∀ k : Fin m, rest k ∉ A s <;> by_cases hB : ∀ k : Fin m, rest k ∉ B s
        · rw [ite_eq_left_iff.mpr fun h => absurd hA h, ite_eq_left_iff.mpr fun h => absurd hB h]
          split_ifs with hAB
          · norm_num
          · exact absurd (fun k hk => hk.elim (hA k) (hB k)) hAB
        · rw [ite_eq_left_iff.mpr fun h => absurd hA h, ite_eq_right_iff.mpr fun h => absurd h hB]
          split_ifs with hAB
          · exact absurd (fun k hk => hAB k (Or.inr hk)) hB
          · norm_num
        · rw [ite_eq_right_iff.mpr fun h => absurd h hA, ite_eq_left_iff.mpr fun h => absurd hB h]
          split_ifs with hAB
          · exact absurd (fun k hk => hAB k (Or.inl hk)) hA
          · norm_num
        · exfalso; push Not at hA hB; exact hnot_both ⟨hA, hB⟩
      rw [hL, one_mul, Finset.prod_eq_one (fun s _ => hsec1 s)]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
      apply mul_nonneg (by dsimp only [indEmpty]; split_ifs <;> norm_num)
      apply Finset.prod_nonneg; intro s _
      dsimp only [indEmpty]
      by_cases hA : ∀ k : Fin m, rest k ∉ A s <;> by_cases hB : ∀ k : Fin m, rest k ∉ B s
      · rw [ite_eq_left_iff.mpr fun h => absurd hA h, ite_eq_left_iff.mpr fun h => absurd hB h]
        split_ifs with hAB
        · norm_num
        · exact absurd (fun k hk => hk.elim (hA k) (hB k)) hAB
      · rw [ite_eq_left_iff.mpr fun h => absurd hA h, ite_eq_right_iff.mpr fun h => absurd h hB]
        split_ifs with hAB
        · exact absurd (fun k hk => hAB k (Or.inr hk)) hB
        · norm_num
      · rw [ite_eq_right_iff.mpr fun h => absurd h hA, ite_eq_left_iff.mpr fun h => absurd hB h]
        split_ifs with hAB
        · exact absurd (fun k hk => hAB k (Or.inl hk)) hA
        · norm_num
      · rw [ite_eq_right_iff.mpr fun h => absurd h hA, ite_eq_right_iff.mpr fun h => absurd h hB]
        split_ifs with hAB
        · exact absurd (fun k hk => hAB k (Or.inl hk)) hA
        · norm_num
  have hS_meas : ∀ σ : Fin 4 → Fin 3, MeasurableSet (openLune u v ∪ ⋃ s : Fin 4, Ssec s (σ s)) := by
    intro σ
    refine hL_meas.union (MeasurableSet.iUnion fun s => ?_)
    dsimp only [Ssec]
    match (σ s).1 with
    | 0 => exact (hAB_meas s).1
    | 1 => exact (hAB_meas s).2
    | _ + 2 => exact (hAB_meas s).1.union (hAB_meas s).2
  have hS_vol : ∀ σ : Fin 4 → Fin 3,
      (volume ((openLune u v ∪ ⋃ s : Fin 4, Ssec s (σ s)) ∩ unitCube3)).toReal =
        (cL + (∑ s : Fin 4, if σ s = 2 then (2 : ℝ) else 1) * v4R) * d ^ 3 := by
    intro σ
    have hsub_cube : openLune u v ∪ ⋃ s : Fin 4, Ssec s (σ s) ⊆ unitCube3 := by
      refine Set.union_subset hL_sub (Set.iUnion_subset fun s => ?_)
      dsimp only [Ssec]
      match (σ s).1 with
      | 0 => exact hA_sub s
      | 1 => exact hB_sub s
      | _ + 2 => exact Set.union_subset (hA_sub s) (hB_sub s)
    rw [Set.inter_eq_left.mpr hsub_cube]
    have hdj_L : Disjoint (openLune u v) (⋃ s : Fin 4, Ssec s (σ s)) := by
      rw [Set.disjoint_iUnion_right]; intro s; dsimp only [Ssec]
      match (σ s).1 with
      | 0 => exact (hAB_lune s).1.symm
      | 1 => exact (hAB_lune s).2.symm
      | _ + 2 => exact Disjoint.union_right (hAB_lune s).1.symm (hAB_lune s).2.symm
    have hdj_S : Pairwise (fun s1 s2 : Fin 4 => Disjoint (Ssec s1 (σ s1)) (Ssec s2 (σ s2))) := by
      intro s1 s2 hne; dsimp only [Ssec]
      have hAA := (hAB_sec s1 s2 hne).1
      have hBB := (hAB_sec s1 s2 hne).2
      have hAB1 := hAB_disj s1 s2
      have hBA1 := (hAB_disj s2 s1).symm
      match (σ s1).1, (σ s2).1 with
      | 0, 0 => exact hAA
      | 0, 1 => exact hAB1
      | 0, _ + 2 => exact Disjoint.union_right hAA hAB1
      | 1, 0 => exact hBA1
      | 1, 1 => exact hBB
      | 1, _ + 2 => exact Disjoint.union_right hBA1 hBB
      | _ + 2, 0 => exact Disjoint.union_left hAA hBA1
      | _ + 2, 1 => exact Disjoint.union_left hAB1 hBB
      | _ + 2, _ + 2 => exact Disjoint.union_left (Disjoint.union_right hAA hAB1) (Disjoint.union_right hBA1 hBB)
    rw [measure_union hdj_L (MeasurableSet.iUnion fun s => by
          dsimp only [Ssec]; match (σ s).1 with
          | 0 => exact (hAB_meas s).1 | 1 => exact (hAB_meas s).2 | _ + 2 => exact (hAB_meas s).1.union (hAB_meas s).2),
        measure_iUnion hdj_S (fun s => by
          dsimp only [Ssec]; match (σ s).1 with
          | 0 => exact (hAB_meas s).1 | 1 => exact (hAB_meas s).2 | _ + 2 => exact (hAB_meas s).1.union (hAB_meas s).2),
        tsum_fintype]
    have hvol_L : volume (openLune u v) = ENNReal.ofReal (cL * d ^ 3) := by
      unfold openLune cL
      have := volume_lune_point3 u v
      convert this using 2
    have hvol_S : ∀ s : Fin 4, volume (Ssec s (σ s)) =
        ENNReal.ofReal ((if σ s = 2 then (2 : ℝ) else 1) * v4R * d ^ 3) := by
      intro s
      have hv4nn : 0 ≤ v4R * d ^ 3 := by unfold v4R vol3DNum vol3DDen; positivity
      have h012 : σ s = 0 ∨ σ s = 1 ∨ σ s = 2 := by
        rcases h : σ s with ⟨k, hk⟩
        interval_cases k
        · left; rfl
        · right; left; rfl
        · right; right; rfl
      rcases h012 with h | h | h <;> rw [h]
      · simp [Ssec, (hAB_vol s).1, d]
      · simp [Ssec, (hAB_vol s).2, d]
      · dsimp only [Ssec]; simp only [↓reduceIte]
        rw [measure_union (hAB_disj s s) (hAB_meas s).2, (hAB_vol s).1, (hAB_vol s).2,
            ← ENNReal.ofReal_add hv4nn hv4nn]
        congr 1; ring
    rw [hvol_L]
    simp_rw [hvol_S]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => by
          have : (0 : ℝ) ≤ if σ s = 2 then 2 else 1 := by split_ifs <;> norm_num
          unfold v4R vol3DNum vol3DDen; positivity),
        ← ENNReal.ofReal_add (by unfold cL; positivity [Real.pi_pos])
          (Finset.sum_nonneg fun s _ => by
            have : (0 : ℝ) ≤ if σ s = 2 then 2 else 1 := by split_ifs <;> norm_num
            unfold v4R vol3DNum vol3DDen; positivity)]
    rw [ENNReal.toReal_ofReal (by
      have h1 : 0 ≤ cL * d ^ 3 := by unfold cL; positivity [Real.pi_pos]
      have h2 : 0 ≤ ∑ s : Fin 4, (if σ s = 2 then (2 : ℝ) else 1) * v4R * d ^ 3 :=
        Finset.sum_nonneg fun s _ => by
          have : (0 : ℝ) ≤ if σ s = 2 then 2 else 1 := by split_ifs <;> norm_num
          unfold v4R vol3DNum vol3DDen; positivity
      linarith)]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have hint_lhs : Integrable (fun rest : Fin m → Point3 =>
      if (∀ k : Fin m, dist u (rest k) < d → ¬ dist v (rest k) < d) ∧
         (∀ k l : Fin m, ¬ (dist u (rest k) < d ∧ dist (rest k) (rest l) < d ∧ dist (rest l) v < d))
      then (1 : ℝ) else 0) (piCube3 m) := by
    have hms1 : MeasurableSet {rest : Fin m → Point3 | ∀ k : Fin m, dist u (rest k) < d → ¬ dist v (rest k) < d} := by
      have : {rest : Fin m → Point3 | ∀ k : Fin m, dist u (rest k) < d → ¬ dist v (rest k) < d} =
          ⋂ k : Fin m, ((fun rest : Fin m → Point3 => dist u (rest k)) ⁻¹' Iio d)ᶜ ∪
                       ((fun rest : Fin m → Point3 => dist v (rest k)) ⁻¹' Iio d)ᶜ := by
        ext rest; simp [imp_iff_not_or]
      rw [this]
      exact MeasurableSet.iInter fun k =>
        (measurableSet_Iio.preimage (continuous_const.dist (continuous_apply k)).measurable).compl.union
        (measurableSet_Iio.preimage (continuous_const.dist (continuous_apply k)).measurable).compl
    have hms2 : MeasurableSet {rest : Fin m → Point3 | ∀ k l : Fin m,
        ¬ (dist u (rest k) < d ∧ dist (rest k) (rest l) < d ∧ dist (rest l) v < d)} := by
      have : {rest : Fin m → Point3 | ∀ k l : Fin m,
          ¬ (dist u (rest k) < d ∧ dist (rest k) (rest l) < d ∧ dist (rest l) v < d)} =
          ⋂ k : Fin m, ⋂ l : Fin m,
            (((fun rest : Fin m → Point3 => dist u (rest k)) ⁻¹' Iio d) ∩
             ((fun rest : Fin m → Point3 => dist (rest k) (rest l)) ⁻¹' Iio d) ∩
             ((fun rest : Fin m → Point3 => dist (rest l) v) ⁻¹' Iio d))ᶜ := by
        ext rest
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_Iio, and_assoc]
      rw [this]
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun l =>
        (((measurableSet_Iio.preimage (continuous_const.dist (continuous_apply k)).measurable).inter
          (measurableSet_Iio.preimage ((continuous_apply k).dist (continuous_apply l)).measurable)).inter
          (measurableSet_Iio.preimage ((continuous_apply l).dist continuous_const).measurable)).compl
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Measurable.ite (hms1.inter hms2) measurable_const measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun rest => by split_ifs <;> norm_num)
  have hint_term : ∀ σ : Fin 4 → Fin 3, Integrable (fun rest : Fin m → Point3 =>
      (∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1) *
        indEmpty (openLune u v ∪ ⋃ s : Fin 4, Ssec s (σ s)) rest) (piCube3 m) := by
    intro σ
    apply Integrable.const_mul
    have hms : MeasurableSet {rest : Fin m → Point3 | ∀ k : Fin m, rest k ∉ openLune u v ∪ ⋃ s : Fin 4, Ssec s (σ s)} := by
      have : {rest : Fin m → Point3 | ∀ k : Fin m, rest k ∉ openLune u v ∪ ⋃ s : Fin 4, Ssec s (σ s)} =
          Set.univ.pi (fun _ : Fin m => (openLune u v ∪ ⋃ s : Fin 4, Ssec s (σ s))ᶜ) := by
        ext rest; simp
      rw [this]; exact MeasurableSet.univ_pi fun _ => (hS_meas σ).compl
    have hmeas_ind : Measurable (indEmpty (openLune u v ∪ ⋃ s : Fin 4, Ssec s (σ s))) := by
      convert Measurable.ite hms measurable_const measurable_const; exact Classical.decPred _
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas_ind.aestronglyMeasurable
      (Filter.Eventually.of_forall fun rest => by dsimp only [indEmpty]; split_ifs <;> norm_num)
  have hmono := MeasureTheory.integral_mono hint_lhs (integrable_finset_sum_fun Finset.univ fun σ _ => hint_term σ) hpw
  rw [integral_finset_sum_fun Finset.univ fun σ _ => hint_term σ] at hmono
  refine le_trans hmono (le_of_eq ?_)
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hemp : (∫ rest : Fin m → Point3, indEmpty (openLune u v ∪ ⋃ s : Fin 4, Ssec s (σ s)) rest ∂piCube3 m) =
      (1 - (volume ((openLune u v ∪ ⋃ s : Fin 4, Ssec s (σ s)) ∩ unitCube3)).toReal) ^ m := by
    dsimp only [indEmpty]
    convert integral_empty_ind (m := m) (S := openLune u v ∪ ⋃ s : Fin 4, Ssec s (σ s)) (hS_meas σ)
  rw [MeasureTheory.integral_const_mul, hemp, hS_vol σ]


theorem base_plus_bypass_identity :
    ((43 : ℝ) / 50) -
      ∫ s in (0 : ℝ)..((43 : ℝ) / 50),
        2 * Real.pi * ((43 : ℝ) / 50 - s) * s ^ 2 *
          Real.exp (-cL * s ^ 3) * (1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2) ^ 4 =
      (∫ r in (0 : ℝ)..((43 : ℝ) / 50), f1b r) +
      (∫ s in (0 : ℝ)..((43 : ℝ) / 50), gBy s) := by
  have h1 : (∫ s in (0 : ℝ)..((43 : ℝ) / 50),
      2 * Real.pi * ((43 : ℝ) / 50 - s) * s ^ 2 * Real.exp (-cL * s ^ 3)) =
      (8 / 5 : ℝ) * ((43 : ℝ) / 50) - ∫ s in (0 : ℝ)..((43 : ℝ) / 50), (8 / 5 : ℝ) * Real.exp (-cL * s ^ 3) := by
    have huv := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := ((43 : ℝ) / 50))
      (u := fun s => (43 : ℝ) / 50 - s) (u' := fun _ => (-1 : ℝ))
      (v := fun s => -(8 / 5 : ℝ) * Real.exp (-cL * s ^ 3))
      (v' := fun s => 2 * Real.pi * s ^ 2 * Real.exp (-cL * s ^ 3))
      (fun s _ => by simpa using (hasDerivAt_id s).const_sub ((43 : ℝ) / 50))
      (fun s _ => by
        have := (((hasDerivAt_pow 3 s).const_mul (-cL)).exp).const_mul (-(8 / 5 : ℝ))
        convert this using 1; unfold cL; ring)
      intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hlhs : (∫ s in (0 : ℝ)..((43 : ℝ) / 50),
        2 * Real.pi * ((43 : ℝ) / 50 - s) * s ^ 2 * Real.exp (-cL * s ^ 3)) =
        ∫ s in (0 : ℝ)..((43 : ℝ) / 50), ((43 : ℝ) / 50 - s) * (2 * Real.pi * s ^ 2 * Real.exp (-cL * s ^ 3)) :=
      intervalIntegral.integral_congr fun s _ => by ring
    have hrhs : (∫ s in (0 : ℝ)..((43 : ℝ) / 50), (-1 : ℝ) * (-(8 / 5 : ℝ) * Real.exp (-cL * s ^ 3))) =
        ∫ s in (0 : ℝ)..((43 : ℝ) / 50), (8 / 5 : ℝ) * Real.exp (-cL * s ^ 3) :=
      intervalIntegral.integral_congr fun s _ => by ring
    rw [hlhs, huv, hrhs]; norm_num
  have h2 : (∫ r in (0 : ℝ)..((43 : ℝ) / 50), f1b r) =
      (∫ r in (0 : ℝ)..((43 : ℝ) / 50), (8 / 5 : ℝ) * Real.exp (-cL * r ^ 3)) - (3 / 5 : ℝ) * ((43 : ℝ) / 50) := by
    unfold f1b
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]; ring
  have h3 : (∫ s in (0 : ℝ)..((43 : ℝ) / 50),
      2 * Real.pi * ((43 : ℝ) / 50 - s) * s ^ 2 * Real.exp (-cL * s ^ 3) *
        (1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2) ^ 4) +
      (∫ s in (0 : ℝ)..((43 : ℝ) / 50), gBy s) =
      ∫ s in (0 : ℝ)..((43 : ℝ) / 50),
        2 * Real.pi * ((43 : ℝ) / 50 - s) * s ^ 2 * Real.exp (-cL * s ^ 3) := by
    rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by unfold gBy; fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    unfold gBy; ring
  linarith


private noncomputable def eeR0 : ℝ := 43 / 50

private noncomputable def eeBdryErr (n : ℕ) : ℝ :=
  eeR0 * (1 - (1 - 2 * eeR0 / (n : ℝ) ^ (1 / 3 : ℝ)) ^ 3) * (4 * Real.pi / 3 * eeR0 ^ 3)

private noncomputable def eeCSig (σ : Fin 4 → Fin 3) : ℝ :=
  cL + (∑ j : Fin 4, if σ j = 2 then (2 : ℝ) else 1) * v4R

private noncomputable def eeInt81 (n : ℕ) : ℝ :=
  ∑ σ : Fin 4 → Fin 3,
    (∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1) *
      ∫ s in (0 : ℝ)..eeR0,
        4 * Real.pi * s ^ 2 * (eeR0 - s) * (1 - eeCSig σ * s ^ 3 / (n : ℝ)) ^ (n - 2)

private noncomputable def eeF (n : ℕ) : ℝ :=
  eeR0 * (1 - 1 / (n : ℝ)) - ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ)) * (2 * eeBdryErr n + eeInt81 n)

private noncomputable def eeInC (α : ℝ) : Set Point3 :=
  innerCube3 (eeR0 / α)

private noncomputable def eeEdgeTerm {n : ℕ} (α : ℝ) (P : Fin n → Point3) (i j : Fin n) : ℝ :=
  if i ≠ j ∧ dist (P i) (P j) ≤ eeR0 / α ∧ emptyLune P i j ∧ no4Bypass P i j
  then eeR0 - α * dist (P i) (P j) else 0

private noncomputable def eeS81 (n : ℕ) (r : ℝ) : ℝ :=
  ∑ σ : Fin 4 → Fin 3,
    (∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1) * (1 - eeCSig σ * r ^ 3) ^ (n - 2)

private noncomputable def eeG1 (α : ℝ) (u v : Point3) : ℝ :=
  if u ∉ eeInC α ∧ dist u v ≤ eeR0 / α then eeR0 else 0

private noncomputable def eeG2 (α : ℝ) (u v : Point3) : ℝ :=
  if v ∉ eeInC α ∧ dist u v ≤ eeR0 / α then eeR0 else 0

private noncomputable def eeG3 (n : ℕ) (α : ℝ) (u v : Point3) : ℝ :=
  if u ∈ eeInC α ∧ dist u v ≤ eeR0 / α then (eeR0 - α * dist u v) * eeS81 n (dist u v) else 0

private noncomputable def eeH (n : ℕ) (α : ℝ) (u v : Point3) : ℝ :=
  if dist u v ≤ eeR0 / α then (eeR0 - α * dist u v) *
    (∫ rest : Fin (n - 2) → Point3,
      (if (∀ k : Fin (n - 2), dist u (rest k) < dist u v → ¬ dist v (rest k) < dist u v) ∧
          (∀ k l : Fin (n - 2), ¬ (dist u (rest k) < dist u v ∧ dist (rest k) (rest l) < dist u v ∧ dist (rest l) v < dist u v))
       then (1 : ℝ) else 0) ∂piCube3 (n - 2))
  else 0

private theorem ee_G12_ub {n : ℕ} (hn : 150 ≤ n)
    (hint_G1 : Integrable (fun p : Point3 × Point3 => eeG1 ((n : ℝ) ^ (1 / 3 : ℝ)) p.1 p.2) (unifCube3.prod unifCube3))
    (hint_G2 : Integrable (fun p : Point3 × Point3 => eeG2 ((n : ℝ) ^ (1 / 3 : ℝ)) p.1 p.2) (unifCube3.prod unifCube3)) :
    (∫ u, ∫ v, eeG1 ((n : ℝ) ^ (1 / 3 : ℝ)) u v ∂unifCube3 ∂unifCube3) ≤ eeBdryErr n / (n : ℝ) ∧
    (∫ u, ∫ v, eeG2 ((n : ℝ) ^ (1 / 3 : ℝ)) u v ∂unifCube3 ∂unifCube3) ≤ eeBdryErr n / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set α : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hn_pos _
  have hα3 : α ^ 3 = (n : ℝ) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hα_ge5 : (5 : ℝ) ≤ α := by
    have h125 : (125 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 125 ≤ n)
    have hpow : (5 : ℝ) ^ 3 ≤ α ^ 3 := by linarith [hα3]
    nlinarith [sq_nonneg (α - 5)]
  have hR0_le : 2 * (eeR0 / α) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hα_pos]; unfold eeR0; linarith
  have hR0_le_third : 3 * (eeR0 / α) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hα_pos]; unfold eeR0; linarith
  have hinC_meas : MeasurableSet (eeInC α) := innerCube3_measurableSet (eeR0 / α)
  have heeR0_pos : (0 : ℝ) < eeR0 := by unfold eeR0; norm_num
  have hinC_sub : eeInC α ⊆ unitCube3 := fun x hx k =>
    ⟨by linarith [(hx k).1, div_pos heeR0_pos hα_pos],
     by linarith [(hx k).2, div_pos heeR0_pos hα_pos]⟩
  have hint_G1_ub : (∫ u, ∫ v, eeG1 α u v ∂unifCube3 ∂unifCube3) ≤ eeBdryErr n / (n : ℝ) := by
    have hinner : ∀ u : Point3, (∫ v, eeG1 α u v ∂unifCube3) ≤
        if u ∉ (eeInC α) then eeR0 * (4 * Real.pi / 3 * (eeR0 / α) ^ 3) else 0 := by
      intro u
      by_cases hu : u ∉ (eeInC α)
      · rw [ite_eq_left_iff.mpr fun h => absurd hu h]
        have heq : (fun v : Point3 => eeG1 α u v) = Set.indicator (Metric.closedBall u (eeR0 / α)) (fun _ => eeR0) := by
          ext v; unfold eeG1 Set.indicator; split_ifs with h1 h2 h2
          · rfl
          · exact absurd (by simpa [Metric.mem_closedBall, dist_comm] using h1.2) h2
          · exact absurd ⟨hu, by simpa [Metric.mem_closedBall, dist_comm] using h2⟩ h1
          · rfl
        rw [heq, MeasureTheory.integral_indicator measurableSet_closedBall, MeasureTheory.setIntegral_const,
            smul_eq_mul, Measure.real, mul_comm]
        apply mul_le_mul_of_nonneg_left _ (by unfold eeR0; norm_num)
        unfold unifCube3
        rw [Measure.restrict_apply measurableSet_closedBall]
        have hle : volume (Metric.closedBall u (eeR0 / α) ∩ unitCube3) ≤ volume (Metric.closedBall u (eeR0 / α)) :=
          measure_mono Set.inter_subset_left
        rw [volume_closedBall_point3 u (div_nonneg (by unfold eeR0; norm_num) hα_pos.le)] at hle
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rwa [ENNReal.toReal_ofReal (by unfold eeR0; positivity [Real.pi_pos])] at hto
      · rw [ite_eq_right_iff.mpr fun h => absurd h hu]
        have : (fun v : Point3 => eeG1 α u v) = fun _ => 0 := by ext v; simp [eeG1, hu]
        rw [this]; simp
    have hrhs_int : Integrable (fun u : Point3 => if u ∉ (eeInC α) then eeR0 * (4 * Real.pi / 3 * (eeR0 / α) ^ 3) else 0) unifCube3 :=
      Integrable.mono' (integrable_const (eeR0 * (4 * Real.pi / 3 * (eeR0 / α) ^ 3)))
        (Measurable.ite hinC_meas.compl measurable_const measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          by_cases hu : u ∉ (eeInC α)
          · rw [ite_eq_left_iff.mpr fun h => absurd hu h,
                Real.norm_of_nonneg (by unfold eeR0; positivity [Real.pi_pos])]
          · rw [ite_eq_right_iff.mpr fun h => absurd h hu, norm_zero]
            unfold eeR0; positivity [Real.pi_pos])
    refine le_trans (MeasureTheory.integral_mono hint_G1.integral_prod_left hrhs_int hinner) (le_of_eq ?_)
    have hind : (fun u : Point3 => if u ∉ (eeInC α) then eeR0 * (4 * Real.pi / 3 * (eeR0 / α) ^ 3) else 0) =
        Set.indicator (eeInC α)ᶜ (fun _ => eeR0 * (4 * Real.pi / 3 * (eeR0 / α) ^ 3)) := by ext u; simp [Set.indicator]
    rw [hind, MeasureTheory.integral_indicator hinC_meas.compl, MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
    have hcomp_vol : (unifCube3 (eeInC α)ᶜ).toReal = 1 - (1 - 2 * eeR0 / α) ^ 3 := by
      have h1 : unifCube3 (eeInC α)ᶜ = 1 - unifCube3 (eeInC α) := by
        have := measure_compl hinC_meas (measure_ne_top unifCube3 (eeInC α))
        rwa [measure_univ] at this
      rw [h1]
      have h2 : unifCube3 (eeInC α) = ENNReal.ofReal ((1 - 2 * eeR0 / α) ^ 3) := by
        unfold unifCube3; rw [Measure.restrict_apply hinC_meas, Set.inter_eq_left.mpr hinC_sub]
        unfold eeInC; rw [volume_innerCube3 (div_nonneg (by unfold eeR0; norm_num) hα_pos.le) hR0_le]
        congr 1; ring
      have h2R0 : 2 * eeR0 / α ≤ 1 := by rwa [← mul_div_assoc] at hR0_le
      rw [h2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (pow_nonneg (by linarith) 3),
          ENNReal.toReal_ofReal (by
            have hnn : 0 ≤ 2 * eeR0 / α := by unfold eeR0; positivity
            have hle1 : (1 - 2 * eeR0 / α) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
            linarith)]
    rw [hcomp_vol, div_pow, hα3]; unfold eeBdryErr; ring
  have hint_G2_ub : (∫ u, ∫ v, eeG2 α u v ∂unifCube3 ∂unifCube3) ≤ eeBdryErr n / (n : ℝ) := by
    rw [MeasureTheory.integral_integral_swap hint_G2]
    have heq : ∀ v u : Point3, eeG2 α u v = eeG1 α v u := fun v u => by simp [eeG1, eeG2, dist_comm]
    simp_rw [heq]; exact hint_G1_ub
  exact ⟨hint_G1_ub, hint_G2_ub⟩

private theorem ee_G3_ub {n : ℕ} (hn : 150 ≤ n) :
    (∫ u, ∫ v, eeG3 n ((n : ℝ) ^ (1 / 3 : ℝ)) u v ∂unifCube3 ∂unifCube3) ≤ eeInt81 n / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set α : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hn_pos _
  have hα3 : α ^ 3 = (n : ℝ) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hα_ge5 : (5 : ℝ) ≤ α := by
    have h125 : (125 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 125 ≤ n)
    have hpow : (5 : ℝ) ^ 3 ≤ α ^ 3 := by linarith [hα3]
    nlinarith [sq_nonneg (α - 5)]
  have hR0_le : 2 * (eeR0 / α) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hα_pos]; unfold eeR0; linarith
  have hR0_le_third : 3 * (eeR0 / α) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hα_pos]; unfold eeR0; linarith
  have hinC_meas : MeasurableSet (eeInC α) := innerCube3_measurableSet (eeR0 / α)
  have heeR0_pos : (0 : ℝ) < eeR0 := by unfold eeR0; norm_num
  have hinC_sub : eeInC α ⊆ unitCube3 := fun x hx k =>
    ⟨by linarith [(hx k).1, div_pos heeR0_pos hα_pos],
     by linarith [(hx k).2, div_pos heeR0_pos hα_pos]⟩
  have hinner_eq : ∀ u ∈ (eeInC α), (∫ v, eeG3 n α u v ∂unifCube3) = eeInt81 n / (n : ℝ) := by
    intro u hu
    have heq_ind : (fun v : Point3 => eeG3 n α u v) =
        Set.indicator (Metric.closedBall u (eeR0 / α)) (fun v => (eeR0 - α * dist u v) * eeS81 n (dist u v)) := by
      ext v; simp [eeG3, hu, Set.indicator, Metric.mem_closedBall, dist_comm]
    rw [heq_ind, MeasureTheory.integral_indicator measurableSet_closedBall]
    unfold unifCube3
    rw [Measure.restrict_restrict measurableSet_closedBall,
        Set.inter_eq_left.mpr (closedBall_subset_unitCube3 hu)]
    have hball_img : Metric.closedBall u (eeR0 / α) = (fun w => u + w) '' Metric.closedBall (0 : Point3) (eeR0 / α) := by
      ext v; simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro hv; exact ⟨v - u, by rwa [← dist_eq_norm], by abel⟩
      · rintro ⟨w, hw, rfl⟩; simpa [dist_add_self_left] using hw
    rw [hball_img, (MeasureTheory.measurePreserving_add_left (volume : Measure Point3) u).setIntegral_image_emb
      (Homeomorph.addLeft u).measurableEmbedding]
    have hdist : ∀ w : Point3, dist u (u + w) = ‖w‖ := fun w => by simp [dist_self_add_right]
    simp_rw [hdist]
    unfold eeS81
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum_fun Finset.univ fun σ _ =>
      (by fun_prop : Continuous fun w : Point3 => (eeR0 - α * ‖w‖) *
        ((∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1) * (1 - eeCSig σ * ‖w‖ ^ 3) ^ (n - 2))).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Point3) (eeR0 / α))]
    unfold eeInt81; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hpull : (fun w : Point3 => (eeR0 - α * ‖w‖) *
        ((∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1) * (1 - eeCSig σ * ‖w‖ ^ 3) ^ (n - 2))) =
        fun w => (∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1) *
          ((eeR0 - α * ‖w‖) * (1 - eeCSig σ * ‖w‖ ^ 3) ^ (n - 2)) := by ext w; ring
    rw [hpull, MeasureTheory.integral_const_mul, mul_div_assoc]
    congr 1
    let gσ (r : ℝ) : ℝ := (eeR0 - α * r) * (1 - eeCSig σ * r ^ 3) ^ (n - 2)
    let gσ' (r : ℝ) : ℝ :=
      (-α) * (1 - eeCSig σ * r ^ 3) ^ (n - 2) +
      (eeR0 - α * r) * (((n - 2 : ℕ) : ℝ) * (1 - eeCSig σ * r ^ 3) ^ (n - 2 - 1) * (-3 * eeCSig σ * r ^ 2))
    have hgσ_deriv : ∀ r ∈ Set.Icc (0 : ℝ) (eeR0 / α), HasDerivAt gσ (gσ' r) r := by
      intro r _
      have d1 : HasDerivAt (fun x => eeR0 - α * x) (-α) r := by
        have := ((hasDerivAt_id r).const_mul α).const_sub eeR0; simpa using this
      have d2 : HasDerivAt (fun x => (1 - eeCSig σ * x ^ 3) ^ (n - 2))
          (((n - 2 : ℕ) : ℝ) * (1 - eeCSig σ * r ^ 3) ^ (n - 2 - 1) * (-3 * eeCSig σ * r ^ 2)) r := by
        have di : HasDerivAt (fun x => 1 - eeCSig σ * x ^ 3) (-3 * eeCSig σ * r ^ 2) r := by
          have := ((hasDerivAt_pow 3 r).const_mul (eeCSig σ)).const_sub 1
          convert this using 1; ring
        exact di.pow (n - 2)
      exact d1.mul d2
    have hgσ_R : gσ (eeR0 / α) = 0 := by
      dsimp only [gσ]; rw [mul_div_cancel₀ _ hα_pos.ne', sub_self, zero_mul]
    have hrad := integral_radial_closedBall (div_nonneg (by unfold eeR0; norm_num) hα_pos.le)
      hgσ_deriv (by dsimp only [gσ']; fun_prop : Continuous gσ').continuousOn hgσ_R
    rw [hrad]
    have hscale := intervalIntegral.integral_comp_div
      (f := fun r : ℝ => 4 * Real.pi * r ^ 2 * gσ r) (a := (0 : ℝ)) (b := eeR0) (c := α)
    simp only [zero_div, smul_eq_mul] at hscale
    have hmul_eq : (∫ r in (0 : ℝ)..(eeR0 / α), 4 * Real.pi * r ^ 2 * gσ r) =
        (∫ s in (0 : ℝ)..eeR0, 4 * Real.pi * s ^ 2 * (eeR0 - s) * (1 - eeCSig σ * s ^ 3 / (n : ℝ)) ^ (n - 2)) / (n : ℝ) := by
      rw [eq_div_iff hn_pos.ne']
      have h1 : (∫ s in (0 : ℝ)..eeR0, 4 * Real.pi * (s / α) ^ 2 * gσ (s / α)) * (n : ℝ) =
          ∫ s in (0 : ℝ)..eeR0, 4 * Real.pi * (s / α) ^ 2 * gσ (s / α) * (n : ℝ) :=
        (intervalIntegral.integral_mul_const _ _).symm
      have h2 : (∫ r in (0 : ℝ)..(eeR0 / α), 4 * Real.pi * r ^ 2 * gσ r) * (n : ℝ) =
          (∫ s in (0 : ℝ)..eeR0, 4 * Real.pi * (s / α) ^ 2 * gσ (s / α)) * (α ^ 2) := by
        calc (∫ r in (0 : ℝ)..(eeR0 / α), 4 * Real.pi * r ^ 2 * gσ r) * (n : ℝ)
            = α ^ 2 * (α * ∫ r in (0 : ℝ)..(eeR0 / α), 4 * Real.pi * r ^ 2 * gσ r) := by rw [← hα3]; ring
          _ = α ^ 2 * ∫ s in (0 : ℝ)..eeR0, 4 * Real.pi * (s / α) ^ 2 * gσ (s / α) := by rw [← hscale hα_pos.ne']
          _ = (∫ s in (0 : ℝ)..eeR0, 4 * Real.pi * (s / α) ^ 2 * gσ (s / α)) * α ^ 2 := by ring
      rw [h2, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun s _ => ?_
      dsimp only [gσ]
      rw [mul_div_cancel₀ _ hα_pos.ne', div_pow, div_pow, hα3]
      field_simp [hα_pos.ne']
    exact hmul_eq
  have houter_eq : (fun u : Point3 => ∫ v, eeG3 n α u v ∂unifCube3) =
      Set.indicator (eeInC α) (fun _ => eeInt81 n / (n : ℝ)) := by
    ext u; by_cases hu : u ∈ (eeInC α)
    · simp only [Set.indicator_of_mem hu]; exact hinner_eq u hu
    · simp only [Set.indicator_of_notMem hu]
      have : (fun v : Point3 => eeG3 n α u v) = fun _ => 0 := by ext v; simp [eeG3, hu]
      rw [this]; simp
  rw [houter_eq, MeasureTheory.integral_indicator hinC_meas, MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
  have hint81_nn : 0 ≤ eeInt81 n / (n : ℝ) := by
    let uc : Point3 := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2]
    have huc : uc ∈ (eeInC α) := fun k => by
      fin_cases k <;> simp [uc] <;> constructor <;> linarith [hR0_le]
    rw [← hinner_eq uc huc]
    apply MeasureTheory.integral_nonneg_of_ae
    have hsing : unifCube3 {uc} = 0 := by
      unfold unifCube3; rw [Measure.restrict_apply (measurableSet_singleton uc)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton uc)
    have hae : ∀ᵐ v ∂unifCube3, v ≠ uc := by rw [ae_iff]; simpa [Set.ofPred_eq_eq_singleton] using hsing
    filter_upwards [hae] with v hv
    unfold eeG3; split_ifs with h
    · apply mul_nonneg (by have := (le_div_iff₀' hα_pos).mp h.2; linarith)
      set d := dist uc v
      have hd_pos : 0 < d := dist_pos.mpr hv.symm
      have hd_3 : 3 * d ≤ 1 := le_trans (by linarith [h.2]) hR0_le_third
      let u0 : Point3 := WithLp.toLp 2 ![1 / 2 - d / 2, 1 / 2, 1 / 2]
      let v0 : Point3 := WithLp.toLp 2 ![1 / 2 + d / 2, 1 / 2, 1 / 2]
      have hduv0 : dist u0 v0 = d := by
        rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hd_pos.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [u0, v0, Real.norm_eq_abs, sq_abs]; ring
      have huv0 : u0 ≠ v0 := fun heq => by rw [heq, dist_self] at hduv0; linarith
      have hu0_in : u0 ∈ innerCube3 (dist u0 v0) := by
        rw [hduv0]; intro k; fin_cases k <;> simp [u0] <;> constructor <;> linarith
      have hv0_in : v0 ∈ innerCube3 (dist u0 v0) := by
        rw [hduv0]; intro k; fin_cases k <;> simp [v0] <;> constructor <;> linarith
      have hle := integral_emptyLune_no4Bypass_le (m := n - 2) huv0 hu0_in hv0_in
      rw [hduv0] at hle
      have hnn : 0 ≤ ∫ rest : Fin (n - 2) → Point3,
          (if (∀ k : Fin (n - 2), dist u0 (rest k) < d → ¬ dist v0 (rest k) < d) ∧
              (∀ k l : Fin (n - 2), ¬ (dist u0 (rest k) < d ∧ dist (rest k) (rest l) < d ∧ dist (rest l) v0 < d))
           then (1 : ℝ) else 0) ∂piCube3 (n - 2) :=
        MeasureTheory.integral_nonneg fun _ => by split_ifs <;> norm_num
      exact le_trans hnn (by simpa [eeS81, eeCSig] using hle)
    · exact le_rfl
  have hvol_le1 : (unifCube3 (eeInC α)).toReal ≤ 1 := by
    have := measure_mono (μ := unifCube3) (Set.subset_univ (eeInC α))
    rw [measure_univ] at this
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top this
  nlinarith

private lemma ee_lune_byp_iff {n : ℕ} (hn : 2 ≤ n) (P' : Fin n → Point3)
    (u v : Point3) (rest : Fin (n - 2) → Point3)
    (hP0 : P' ⟨0, by omega⟩ = u) (hP1 : P' ⟨1, by omega⟩ = v)
    (hPk : ∀ k : Fin (n - 2), P' ⟨k.1 + 2, by omega⟩ = rest k) :
    (emptyLune P' ⟨0, by omega⟩ ⟨1, by omega⟩ ∧ no4Bypass P' ⟨0, by omega⟩ ⟨1, by omega⟩) ↔
      ((∀ k : Fin (n - 2), dist u (rest k) < dist u v → ¬ dist v (rest k) < dist u v) ∧
       (∀ k l : Fin (n - 2), ¬ (dist u (rest k) < dist u v ∧ dist (rest k) (rest l) < dist u v ∧ dist (rest l) v < dist u v))) := by
  unfold emptyLune no4Bypass; rw [hP0, hP1]
  constructor
  · rintro ⟨hl, hb⟩
    refine ⟨fun k h1 h2 => hl ⟨k.1 + 2, by omega⟩ ⟨by rwa [hPk k], by rwa [hPk k, dist_comm]⟩,
      fun k l ⟨h1, h2, h3⟩ => hb ⟨k.1 + 2, by omega⟩ ⟨l.1 + 2, by omega⟩
        ⟨by rwa [hPk k], by rwa [hPk k, hPk l], by rwa [hPk l]⟩⟩
  · rintro ⟨hl, hb⟩
    constructor
    · intro k ⟨h1, h2⟩
      by_cases hk0 : k.1 = 0
      · have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this, hP0] at h2; exact lt_irrefl _ h2
      · by_cases hk1 : k.1 = 1
        · have : k = ⟨1, by omega⟩ := Fin.ext hk1; rw [this, hP1] at h1; exact lt_irrefl _ h1
        · have heq : k = ⟨(k.1 - 2) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq, hPk ⟨k.1 - 2, by omega⟩] at h1 h2
          exact hl ⟨k.1 - 2, by omega⟩ h1 (by rwa [dist_comm])
    · intro k l ⟨h1, h2, h3⟩
      by_cases hk1 : k.1 = 1
      · have : k = ⟨1, by omega⟩ := Fin.ext hk1; rw [this, hP1] at h1; exact lt_irrefl _ h1
      · by_cases hl0 : l.1 = 0
        · have : l = ⟨0, by omega⟩ := Fin.ext hl0; rw [this, hP0] at h3; exact lt_irrefl _ h3
        · by_cases hk0 : k.1 = 0
          · have hke : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [hke, hP0] at h2
            by_cases hl1 : l.1 = 1
            · have hle : l = ⟨1, by omega⟩ := Fin.ext hl1; rw [hle, hP1] at h2; exact lt_irrefl _ h2
            · have heql : l = ⟨(l.1 - 2) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [heql, hPk ⟨l.1 - 2, by omega⟩] at h2 h3
              exact hl ⟨l.1 - 2, by omega⟩ h2 (by rwa [dist_comm])
          · have heqk : k = ⟨(k.1 - 2) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [heqk, hPk ⟨k.1 - 2, by omega⟩] at h1 h2
            by_cases hl1 : l.1 = 1
            · have hPl : P' l = v := by rw [show l = ⟨1, by omega⟩ from Fin.ext hl1, hP1]
              rw [hPl] at h2
              exact hl ⟨k.1 - 2, by omega⟩ h1 (by rwa [dist_comm])
            · have hPl : P' l = rest ⟨l.1 - 2, by omega⟩ := by
                have hl_eq : l = ⟨(l.1 - 2) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                exact (congrArg P' hl_eq).trans (hPk ⟨l.1 - 2, by omega⟩)
              rw [hPl] at h2 h3
              exact hb ⟨k.1 - 2, by omega⟩ ⟨l.1 - 2, by omega⟩ ⟨h1, h2, h3⟩

private theorem ee_h01_bound {n : ℕ} (hn : 150 ≤ n)
    (hmeas_edgeTerm : ∀ i j : Fin n, Measurable (fun P : Fin n → Point3 => eeEdgeTerm ((n : ℝ) ^ (1 / 3 : ℝ)) P i j))
    (hint_edgeTerm : ∀ i j : Fin n, Integrable (fun P : Fin n → Point3 => eeEdgeTerm ((n : ℝ) ^ (1 / 3 : ℝ)) P i j) (piCube3 n)) :
    (n : ℝ) * ∫ P, eeEdgeTerm ((n : ℝ) ^ (1 / 3 : ℝ)) P ⟨0, by omega⟩ ⟨1, by omega⟩ ∂piCube3 n ≤
      2 * eeBdryErr n + eeInt81 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set α : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hn_pos _
  have hα3 : α ^ 3 = (n : ℝ) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hα_ge5 : (5 : ℝ) ≤ α := by
    have h125 : (125 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 125 ≤ n)
    have hpow : (5 : ℝ) ^ 3 ≤ α ^ 3 := by linarith [hα3]
    nlinarith [sq_nonneg (α - 5)]
  have hR0_le : 2 * (eeR0 / α) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hα_pos]; unfold eeR0; linarith
  have hR0_le_third : 3 * (eeR0 / α) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hα_pos]; unfold eeR0; linarith
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have hn2 : n = (n - 2) + 1 + 1 := by omega
  let eN : Fin n ≃ Fin ((n - 2) + 1 + 1) := finCongr hn2
  have hmpN : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm)
      (piCube3 ((n - 2) + 1 + 1)) (piCube3 n) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => unifCube3) eN.symm
  have htr := MeasureTheory.integral_map_equiv (μ := piCube3 ((n - 2) + 1 + 1))
    (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm) (fun P => eeEdgeTerm α P i0 i1)
  rw [hmpN.map_eq] at htr
  have hint_tr : Integrable (fun Q : Fin ((n - 2) + 1 + 1) → Point3 =>
      eeEdgeTerm α (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm Q) i0 i1)
      (piCube3 ((n - 2) + 1 + 1)) :=
    (hmpN.integrable_comp_emb (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm).measurableEmbedding).mpr
      (hint_edgeTerm i0 i1)
  have hpeel : (∫ P : Fin n → Point3, eeEdgeTerm α P i0 i1 ∂piCube3 n) =
      ∫ u : Point3, (∫ v : Point3,
        (if dist u v ≤ eeR0 / α then (eeR0 - α * dist u v) *
          (∫ rest : Fin (n - 2) → Point3,
            (if (∀ k : Fin (n - 2), dist u (rest k) < dist u v → ¬ dist v (rest k) < dist u v) ∧
                (∀ k l : Fin (n - 2), ¬ (dist u (rest k) < dist u v ∧ dist (rest k) (rest l) < dist u v ∧ dist (rest l) v < dist u v))
             then (1 : ℝ) else 0) ∂piCube3 (n - 2))
         else 0) ∂unifCube3) ∂unifCube3 := by
    rw [htr, integral_piCube3_succ hint_tr]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    have hcons_m := measurable_fin_cons (m := (n - 2) + 1) u
    have hint_u : Integrable (fun Q' : Fin ((n - 2) + 1) → Point3 =>
        eeEdgeTerm α (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i0 i1)
        (piCube3 ((n - 2) + 1)) :=
      Integrable.mono' (integrable_const eeR0)
        ((hmeas_edgeTerm i0 i1).comp ((MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm).measurable.comp hcons_m)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun Q' => by
          unfold eeEdgeTerm; split_ifs with h
          · rw [Real.norm_of_nonneg (by have := (le_div_iff₀' hα_pos).mp h.2.1; linarith)]
            linarith [mul_nonneg hα_pos.le (dist_nonneg (x := (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i0) (y := (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i1))]
          · simpa using (by unfold eeR0; norm_num : (0 : ℝ) ≤ eeR0))
    dsimp only
    rw [integral_piCube3_succ hint_u]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    by_cases hd : dist u v ≤ eeR0 / α
    · simp only [hd, ↓reduceIte]
      rw [← MeasureTheory.integral_const_mul]
      congr 1; funext rest
      have hP0 : MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest)) i0 = u := by
        have h : eN i0 = 0 := Fin.ext rfl
        rw [piCongrLeft_symm_apply, h, Fin.cons_zero]
      have hP1 : MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest)) i1 = v := by
        have h : eN i1 = (0 : Fin ((n - 2) + 1)).succ := Fin.ext rfl
        rw [piCongrLeft_symm_apply, h, Fin.cons_succ, Fin.cons_zero]
      have hPk : ∀ k : Fin (n - 2),
          MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest)) ⟨k.1 + 2, by omega⟩ = rest k := by
        intro k
        have h : eN ⟨k.1 + 2, by omega⟩ = k.succ.succ := Fin.ext rfl
        rw [piCongrLeft_symm_apply, h, Fin.cons_succ, Fin.cons_succ]
      unfold eeEdgeTerm
      have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      rw [hP0, hP1]
      have hlb := ee_lune_byp_iff (by omega)
        (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest))) u v rest hP0 hP1 hPk
      by_cases hcond : (∀ k : Fin (n - 2), dist u (rest k) < dist u v → ¬ dist v (rest k) < dist u v) ∧
          (∀ k l : Fin (n - 2), ¬ (dist u (rest k) < dist u v ∧ dist (rest k) (rest l) < dist u v ∧ dist (rest l) v < dist u v))
      · have hlb' := hlb.mpr hcond
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨hne01, hd, hlb'.1, hlb'.2⟩ h,
            ite_eq_left_iff.mpr fun h => absurd hcond h, mul_one]
      · rw [ite_eq_right_iff.mpr fun h => absurd (hlb.mp ⟨h.2.2.1, h.2.2.2⟩) hcond,
            ite_eq_right_iff.mpr fun h => absurd h hcond, mul_zero]
    · simp only [hd, ↓reduceIte]
      have hzero : (fun rest : Fin (n - 2) → Point3 =>
          eeEdgeTerm α (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest))) i0 i1) =
          fun _ => 0 := by
        funext rest
        have hP0 : MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest)) i0 = u := by
          have h : eN i0 = 0 := Fin.ext rfl
          rw [piCongrLeft_symm_apply, h, Fin.cons_zero]
        have hP1 : MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest)) i1 = v := by
          have h : eN i1 = (0 : Fin ((n - 2) + 1)).succ := Fin.ext rfl
          rw [piCongrLeft_symm_apply, h, Fin.cons_succ, Fin.cons_zero]
        unfold eeEdgeTerm; rw [hP0, hP1]; simp [hd]
      rw [hzero, MeasureTheory.integral_zero]
  rw [hpeel]
  have hinC_meas : MeasurableSet (eeInC α) := innerCube3_measurableSet (eeR0 / α)
  have heeR0_pos : (0 : ℝ) < eeR0 := by unfold eeR0; norm_num
  have hinC_sub : (eeInC α) ⊆ unitCube3 := fun x hx k =>
    ⟨by linarith [(hx k).1, div_pos heeR0_pos hα_pos],
     by linarith [(hx k).2, div_pos heeR0_pos hα_pos]⟩
  have hH_le : ∀ u v : Point3, u ≠ v → eeH n α u v ≤ eeG1 α u v + eeG2 α u v + eeG3 n α u v := by
    intro u v huv
    have hS81_nn_of_in : ∀ (hu : u ∈ (eeInC α)) (hv : v ∈ (eeInC α)) (hd : dist u v ≤ eeR0 / α),
        eeH n α u v ≤ (eeR0 - α * dist u v) * eeS81 n (dist u v) := by
      intro hu hv hd
      unfold eeH eeS81 eeCSig
      simp only [hd, ↓reduceIte]
      have hsub_u : u ∈ innerCube3 (dist u v) := fun k => ⟨le_trans hd (hu k).1, le_trans (hu k).2 (by linarith)⟩
      have hsub_v : v ∈ innerCube3 (dist u v) := fun k => ⟨le_trans hd (hv k).1, le_trans (hv k).2 (by linarith)⟩
      exact mul_le_mul_of_nonneg_left (integral_emptyLune_no4Bypass_le huv hsub_u hsub_v)
        (by have := (le_div_iff₀' hα_pos).mp hd; linarith)
    have hH_le_R0 : ∀ hd : dist u v ≤ eeR0 / α, eeH n α u v ≤ eeR0 := by
      intro hd
      unfold eeH; simp only [hd, ↓reduceIte]
      have hprob_le1 : (∫ rest : Fin (n - 2) → Point3,
          (if (∀ k : Fin (n - 2), dist u (rest k) < dist u v → ¬ dist v (rest k) < dist u v) ∧
              (∀ k l : Fin (n - 2), ¬ (dist u (rest k) < dist u v ∧ dist (rest k) (rest l) < dist u v ∧ dist (rest l) v < dist u v))
           then (1 : ℝ) else 0) ∂piCube3 (n - 2)) ≤ 1 := by
        have h1 : (1 : ℝ) = ∫ _ : Fin (n - 2) → Point3, (1 : ℝ) ∂piCube3 (n - 2) := by
          rw [MeasureTheory.integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        rw [h1]
        apply MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by split_ifs <;> norm_num)
          (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun _ => by split_ifs <;> norm_num)
      have hfac_nn : 0 ≤ eeR0 - α * dist u v := by have := (le_div_iff₀' hα_pos).mp hd; linarith
      have hfac_le : eeR0 - α * dist u v ≤ eeR0 := by linarith [mul_nonneg hα_pos.le (dist_nonneg (x := u) (y := v))]
      have hprob_nn : 0 ≤ ∫ rest : Fin (n - 2) → Point3,
          (if (∀ k : Fin (n - 2), dist u (rest k) < dist u v → ¬ dist v (rest k) < dist u v) ∧
              (∀ k l : Fin (n - 2), ¬ (dist u (rest k) < dist u v ∧ dist (rest k) (rest l) < dist u v ∧ dist (rest l) v < dist u v))
           then (1 : ℝ) else 0) ∂piCube3 (n - 2) :=
        MeasureTheory.integral_nonneg fun _ => by split_ifs <;> norm_num
      nlinarith
    by_cases hd : dist u v ≤ eeR0 / α
    · by_cases hu : u ∈ (eeInC α)
      · by_cases hv : v ∈ (eeInC α)
        · have h1 := hS81_nn_of_in hu hv hd
          have hg1 : eeG1 α u v = 0 := by simp [eeG1, hu]
          have hg2 : eeG2 α u v = 0 := by simp [eeG2, hv]
          have hg3 : eeG3 n α u v = (eeR0 - α * dist u v) * eeS81 n (dist u v) := by simp [eeG3, hu, hd]
          linarith
        · have h1 := hH_le_R0 hd
          have hg1 : eeG1 α u v = 0 := by simp [eeG1, hu]
          have hg2 : eeG2 α u v = eeR0 := by simp [eeG2, hv, hd]
          have hg3_nn : 0 ≤ eeG3 n α u v := by
            unfold eeG3; simp only [hu, hd, and_self, ↓reduceIte]
            apply mul_nonneg (by have := (le_div_iff₀' hα_pos).mp hd; linarith)
            set d := dist u v
            have hd_pos : 0 < d := dist_pos.mpr huv
            have hd_3 : 3 * d ≤ 1 := le_trans (by linarith) hR0_le_third
            let u0 : Point3 := WithLp.toLp 2 ![1 / 2 - d / 2, 1 / 2, 1 / 2]
            let v0 : Point3 := WithLp.toLp 2 ![1 / 2 + d / 2, 1 / 2, 1 / 2]
            have hduv0 : dist u0 v0 = d := by
              rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hd_pos.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
              simp [u0, v0, Real.norm_eq_abs, sq_abs]; ring
            have huv0 : u0 ≠ v0 := fun h => by rw [h, dist_self] at hduv0; linarith
            have hu0_in : u0 ∈ innerCube3 (dist u0 v0) := by
              rw [hduv0]; intro k; fin_cases k <;> simp [u0] <;> constructor <;> linarith
            have hv0_in : v0 ∈ innerCube3 (dist u0 v0) := by
              rw [hduv0]; intro k; fin_cases k <;> simp [v0] <;> constructor <;> linarith
            have hle := integral_emptyLune_no4Bypass_le (m := n - 2) huv0 hu0_in hv0_in
            rw [hduv0] at hle
            have hnn : 0 ≤ ∫ rest : Fin (n - 2) → Point3,
                (if (∀ k : Fin (n - 2), dist u0 (rest k) < d → ¬ dist v0 (rest k) < d) ∧
                    (∀ k l : Fin (n - 2), ¬ (dist u0 (rest k) < d ∧ dist (rest k) (rest l) < d ∧ dist (rest l) v0 < d))
                 then (1 : ℝ) else 0) ∂piCube3 (n - 2) :=
              MeasureTheory.integral_nonneg fun _ => by split_ifs <;> norm_num
            exact le_trans hnn (by simpa [eeS81, eeCSig] using hle)
          linarith
      · have h1 := hH_le_R0 hd
        have hg1 : eeG1 α u v = eeR0 := by simp [eeG1, hu, hd]
        have hg2_nn : 0 ≤ eeG2 α u v := by
          unfold eeG2; split_ifs
          · unfold eeR0; norm_num
          · exact le_rfl
        have hg3 : eeG3 n α u v = 0 := by simp [eeG3, hu]
        linarith
    · simp [eeH, eeG1, eeG2, eeG3, hd]
  have hH_ae : ∀ u : Point3, ∀ᵐ v ∂unifCube3, eeH n α u v ≤ eeG1 α u v + eeG2 α u v + eeG3 n α u v := by
    intro u
    have hsing : unifCube3 {u} = 0 := by
      unfold unifCube3; rw [Measure.restrict_apply (measurableSet_singleton u)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton u)
    have hae : ∀ᵐ v ∂unifCube3, v ≠ u := by
      rw [ae_iff]; simpa [Set.ofPred_eq_eq_singleton] using hsing
    filter_upwards [hae] with v hv
    exact hH_le u v hv.symm
  have hms_d2 : MeasurableSet {p : Point3 × Point3 | dist p.1 p.2 ≤ eeR0 / α} :=
    measurableSet_le (continuous_fst.dist continuous_snd).measurable measurable_const
  have hms_G1 : MeasurableSet {p : Point3 × Point3 | p.1 ∉ (eeInC α) ∧ dist p.1 p.2 ≤ eeR0 / α} :=
    (hinC_meas.compl.preimage measurable_fst).inter hms_d2
  have hms_G2 : MeasurableSet {p : Point3 × Point3 | p.2 ∉ (eeInC α) ∧ dist p.1 p.2 ≤ eeR0 / α} :=
    (hinC_meas.compl.preimage measurable_snd).inter hms_d2
  have hms_G3 : MeasurableSet {p : Point3 × Point3 | p.1 ∈ (eeInC α) ∧ dist p.1 p.2 ≤ eeR0 / α} :=
    (hinC_meas.preimage measurable_fst).inter hms_d2
  have hint_G1 : Integrable (fun p : Point3 × Point3 => eeG1 α p.1 p.2) (unifCube3.prod unifCube3) :=
    Integrable.mono' (integrable_const eeR0)
      (Measurable.ite hms_G1 measurable_const measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by unfold eeG1; split_ifs <;> (unfold eeR0; norm_num))
  have hint_G2 : Integrable (fun p : Point3 × Point3 => eeG2 α p.1 p.2) (unifCube3.prod unifCube3) :=
    Integrable.mono' (integrable_const eeR0)
      (Measurable.ite hms_G2 measurable_const measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by unfold eeG2; split_ifs <;> (unfold eeR0; norm_num))
  have hint_G3 : Integrable (fun p : Point3 × Point3 => eeG3 n α p.1 p.2) (unifCube3.prod unifCube3) := by
    have hcont_S81 : Continuous (fun p : Point3 × Point3 => (eeR0 - α * dist p.1 p.2) * eeS81 n (dist p.1 p.2)) := by
      unfold eeS81; fun_prop
    have hbd_S81 : ∀ r ∈ Set.Icc (0 : ℝ) (eeR0 / α), |eeS81 n r| ≤ 81 := by
      intro r hr
      unfold eeS81
      calc |∑ σ : Fin 4 → Fin 3, (∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1) * (1 - eeCSig σ * r ^ 3) ^ (n - 2)|
          ≤ ∑ σ : Fin 4 → Fin 3, |(∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1) * (1 - eeCSig σ * r ^ 3) ^ (n - 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _σ : Fin 4 → Fin 3, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro σ _
            rw [abs_mul]
            have hsgn : |∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1| = 1 := by
              rw [Finset.abs_prod]
              exact Finset.prod_eq_one fun s _ => by split_ifs <;> norm_num
            rw [hsgn, one_mul]
            have hc_nn : 0 ≤ eeCSig σ := by
              unfold eeCSig
              have hsum : 0 ≤ ∑ j : Fin 4, if σ j = 2 then (2 : ℝ) else 1 :=
                Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
              exact add_nonneg (by unfold cL; positivity [Real.pi_pos])
                (mul_nonneg hsum (by unfold v4R vol3DNum vol3DDen; norm_num))
            have hc_le : eeCSig σ ≤ 2 := by
              unfold eeCSig
              have h1 : cL ≤ 1.32 := by unfold cL; linarith [Real.pi_lt_d20]
              have h2 : v4R ≤ 0.06 := by unfold v4R vol3DNum vol3DDen; norm_num
              have h3 : (∑ j : Fin 4, if σ j = 2 then (2 : ℝ) else 1) ≤ 8 := by
                calc _ ≤ ∑ _j : Fin 4, (2 : ℝ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
                  _ = 8 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
              have hv4_nn : 0 ≤ v4R := by unfold v4R vol3DNum vol3DDen; norm_num
              nlinarith
            have hr3_le : r ^ 3 ≤ eeR0 ^ 3 / (n : ℝ) := by
              have h1 := pow_le_pow_left₀ hr.1 hr.2 3
              rwa [div_pow, hα3] at h1
            have hcr3 : eeCSig σ * r ^ 3 ≤ 1 := by
              have hR03 : eeR0 ^ 3 ≤ 1 := by unfold eeR0; norm_num
              have hn150 : (150 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              have : eeCSig σ * r ^ 3 ≤ 2 * (1 / 150) := by
                have h1 : eeR0 ^ 3 / (n : ℝ) ≤ 1 / 150 := by
                  rw [div_le_div_iff₀ hn_pos (by norm_num)]; nlinarith
                nlinarith [hc_nn, hc_le, hr3_le, h1]
              linarith
            rw [abs_of_nonneg (pow_nonneg (by linarith) _)]
            exact pow_le_one₀ (by linarith) (by linarith [mul_nonneg hc_nn (pow_nonneg hr.1 3)])
        _ = 81 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]; norm_num
    refine Integrable.mono' (integrable_const (eeR0 * 81))
      (Measurable.ite hms_G3 hcont_S81.measurable measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    unfold eeG3; split_ifs with h
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 : |eeR0 - α * dist p.1 p.2| ≤ eeR0 := by
        have hd_le : α * dist p.1 p.2 ≤ eeR0 := (le_div_iff₀' hα_pos).mp h.2
        rw [abs_of_nonneg (by linarith)]; linarith [mul_nonneg hα_pos.le (dist_nonneg (x := p.1) (y := p.2))]
      have h2 := hbd_S81 (dist p.1 p.2) ⟨dist_nonneg, h.2⟩
      exact mul_le_mul h1 h2 (abs_nonneg _) (by unfold eeR0; norm_num)
    · rw [norm_zero]; unfold eeR0; norm_num
  have ⟨hint_G1_ub, hint_G2_ub⟩ := ee_G12_ub hn hint_G1 hint_G2
  have hint_G3_ub := ee_G3_ub hn
  have hint_u_fn : ∀ u : Point3, Integrable (fun Q' : Fin ((n - 2) + 1) → Point3 =>
      eeEdgeTerm α (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i0 i1)
      (piCube3 ((n - 2) + 1)) := fun u =>
    Integrable.mono' (integrable_const eeR0)
      ((hmeas_edgeTerm i0 i1).comp ((MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm).measurable.comp
        (measurable_fin_cons (m := (n - 2) + 1) u))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Q' => by
        unfold eeEdgeTerm; split_ifs with h
        · rw [Real.norm_of_nonneg (by have := (le_div_iff₀' hα_pos).mp h.2.1; linarith)]
          linarith [mul_nonneg hα_pos.le (dist_nonneg (x := (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i0) (y := (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i1))]
        · simpa using (by unfold eeR0; norm_num : (0 : ℝ) ≤ eeR0))
  have heq_Hu : ∀ u : Point3, eeH n α u = fun v => ∫ rest,
      eeEdgeTerm α (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest))) i0 i1 ∂piCube3 (n - 2) := by
    intro u; funext v; unfold eeH
    by_cases hd : dist u v ≤ eeR0 / α
    · simp only [hd, ↓reduceIte]; rw [← MeasureTheory.integral_const_mul]; congr 1; funext rest
      have hP0 : MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest)) i0 = u := by
        have h : eN i0 = 0 := Fin.ext rfl
        rw [piCongrLeft_symm_apply, h, Fin.cons_zero]
      have hP1 : MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest)) i1 = v := by
        have h : eN i1 = (0 : Fin ((n - 2) + 1)).succ := Fin.ext rfl
        rw [piCongrLeft_symm_apply, h, Fin.cons_succ, Fin.cons_zero]
      have hPk : ∀ k : Fin (n - 2),
          MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest)) ⟨k.1 + 2, by omega⟩ = rest k := by
        intro k
        have h : eN ⟨k.1 + 2, by omega⟩ = k.succ.succ := Fin.ext rfl
        rw [piCongrLeft_symm_apply, h, Fin.cons_succ, Fin.cons_succ]
      have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      unfold eeEdgeTerm; rw [hP0, hP1]
      have hlb := ee_lune_byp_iff (by omega)
        (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest))) u v rest hP0 hP1 hPk
      symm
      by_cases hcond : (∀ k : Fin (n - 2), dist u (rest k) < dist u v → ¬ dist v (rest k) < dist u v) ∧
          (∀ k l : Fin (n - 2), ¬ (dist u (rest k) < dist u v ∧ dist (rest k) (rest l) < dist u v ∧ dist (rest l) v < dist u v))
      · have hlb' := hlb.mpr hcond
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨hne01, hd, hlb'.1, hlb'.2⟩ h,
            ite_eq_left_iff.mpr fun h => absurd hcond h, mul_one]
      · rw [ite_eq_right_iff.mpr fun h => absurd (hlb.mp ⟨h.2.2.1, h.2.2.2⟩) hcond,
            ite_eq_right_iff.mpr fun h => absurd h hcond, mul_zero]
    · simp only [hd, ↓reduceIte]; symm
      have hzero : (fun rest : Fin (n - 2) → Point3 =>
          eeEdgeTerm α (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest))) i0 i1) =
          fun _ => 0 := by
        funext rest
        have hP0 : MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest)) i0 = u := by
          have h : eN i0 = 0 := Fin.ext rfl
          rw [piCongrLeft_symm_apply, h, Fin.cons_zero]
        have hP1 : MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u (Fin.cons v rest)) i1 = v := by
          have h : eN i1 = (0 : Fin ((n - 2) + 1)).succ := Fin.ext rfl
          rw [piCongrLeft_symm_apply, h, Fin.cons_succ, Fin.cons_zero]
        unfold eeEdgeTerm; rw [hP0, hP1]; simp [hd]
      rw [hzero, MeasureTheory.integral_zero]
  have hint_H_u : ∀ u : Point3, Integrable (eeH n α u) unifCube3 := fun u => by
    rw [heq_Hu u]; exact integrable_piCube3_succ (hint_u_fn u)
  have hcomb_u : ∀ u : Point3,
      (∫ v, eeH n α u v ∂unifCube3) ≤
        (∫ v, eeG1 α u v ∂unifCube3) + (∫ v, eeG2 α u v ∂unifCube3) + (∫ v, eeG3 n α u v ∂unifCube3) := by
    intro u
    have hi1 : Integrable (eeG1 α u) unifCube3 :=
      Integrable.mono' (integrable_const eeR0)
        (Measurable.ite (by
          by_cases hu : u ∉ (eeInC α)
          · have : {v : Point3 | u ∉ (eeInC α) ∧ dist u v ≤ eeR0 / α} = Metric.closedBall u (eeR0 / α) := by
              ext v; simp [hu, Metric.mem_closedBall, dist_comm]
            rw [this]; exact measurableSet_closedBall
          · have : {v : Point3 | u ∉ (eeInC α) ∧ dist u v ≤ eeR0 / α} = ∅ := by ext v; simp [hu]
            rw [this]; exact MeasurableSet.empty) measurable_const measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by unfold eeG1; split_ifs <;> (unfold eeR0; norm_num))
    have hi2 : Integrable (eeG2 α u) unifCube3 :=
      Integrable.mono' (integrable_const eeR0)
        (Measurable.ite (hinC_meas.compl.inter (measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const))
          measurable_const measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by unfold eeG2; split_ifs <;> (unfold eeR0; norm_num))
    have hi3 : Integrable (eeG3 n α u) unifCube3 := by
      have h1 : Measurable (eeG3 n α u) := by
        unfold eeG3
        by_cases hu : u ∈ (eeInC α)
        · simp only [hu, true_and]
          exact Measurable.ite (measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const)
            (by unfold eeS81; fun_prop : Continuous fun v => (eeR0 - α * dist u v) * eeS81 n (dist u v)).measurable measurable_const
        · simp only [hu, false_and, ↓reduceIte]; exact measurable_const
      refine Integrable.mono' (integrable_const (eeR0 * 81)) h1.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      unfold eeG3; split_ifs with h
      · rw [Real.norm_eq_abs, abs_mul]
        have hb1 : |eeR0 - α * dist u v| ≤ eeR0 := by
          have hd_le : α * dist u v ≤ eeR0 := (le_div_iff₀' hα_pos).mp h.2
          rw [abs_of_nonneg (by linarith)]; linarith [mul_nonneg hα_pos.le (dist_nonneg (x := u) (y := v))]
        have hb2 : |eeS81 n (dist u v)| ≤ 81 := by
          unfold eeS81
          calc _ ≤ ∑ σ : Fin 4 → Fin 3, |(∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1) * (1 - eeCSig σ * dist u v ^ 3) ^ (n - 2)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _σ : Fin 4 → Fin 3, (1 : ℝ) := by
                apply Finset.sum_le_sum; intro σ _; rw [abs_mul]
                have hsgn : |∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1| = 1 := by
                  rw [Finset.abs_prod]; exact Finset.prod_eq_one fun s _ => by split_ifs <;> norm_num
                rw [hsgn, one_mul]
                have hc_nn : 0 ≤ eeCSig σ := by
                  unfold eeCSig
                  have hsum : 0 ≤ ∑ j : Fin 4, if σ j = 2 then (2 : ℝ) else 1 := Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
                  exact add_nonneg (by unfold cL; positivity [Real.pi_pos])
                    (mul_nonneg hsum (by unfold v4R vol3DNum vol3DDen; norm_num))
                have hc_le : eeCSig σ ≤ 2 := by
                  unfold eeCSig; have h1 : cL ≤ 1.32 := by unfold cL; linarith [Real.pi_lt_d20]
                  have h2 : v4R ≤ 0.06 := by unfold v4R vol3DNum vol3DDen; norm_num
                  have h3 : (∑ j : Fin 4, if σ j = 2 then (2 : ℝ) else 1) ≤ 8 := by
                    calc _ ≤ ∑ _j : Fin 4, (2 : ℝ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
                      _ = 8 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
                  have hv4_nn : 0 ≤ v4R := by unfold v4R vol3DNum vol3DDen; norm_num
                  nlinarith
                have hr3_le : dist u v ^ 3 ≤ eeR0 ^ 3 / (n : ℝ) := by
                  have h1 := pow_le_pow_left₀ dist_nonneg h.2 3; rwa [div_pow, hα3] at h1
                have hcr3 : eeCSig σ * dist u v ^ 3 ≤ 1 := by
                  have hR03 : eeR0 ^ 3 ≤ 1 := by unfold eeR0; norm_num
                  have hn150 : (150 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                  have h1 : eeR0 ^ 3 / (n : ℝ) ≤ 1 / 150 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; nlinarith
                  nlinarith [hc_nn, hc_le, hr3_le, h1]
                rw [abs_of_nonneg (pow_nonneg (by linarith) _)]
                exact pow_le_one₀ (by linarith) (by linarith [mul_nonneg hc_nn (pow_nonneg (dist_nonneg (x := u) (y := v)) 3)])
            _ = 81 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]; norm_num
        exact mul_le_mul hb1 hb2 (abs_nonneg _) (by unfold eeR0; norm_num)
      · rw [norm_zero]; unfold eeR0; norm_num
    have hi12 : Integrable (fun v : Point3 => eeG1 α u v + eeG2 α u v) unifCube3 := hi1.add hi2
    have hi123 : Integrable (fun v : Point3 => eeG1 α u v + eeG2 α u v + eeG3 n α u v) unifCube3 := hi12.add hi3
    have hm := MeasureTheory.integral_mono_ae (hint_H_u u) hi123 (hH_ae u)
    rwa [MeasureTheory.integral_add hi12 hi3, MeasureTheory.integral_add hi1 hi2] at hm
  have hint_H_outer : Integrable (fun u : Point3 => ∫ v, eeH n α u v ∂unifCube3) unifCube3 := by
    have heq_o : (fun u : Point3 => ∫ v, eeH n α u v ∂unifCube3) =
        fun u => ∫ Q', eeEdgeTerm α (MeasurableEquiv.piCongrLeft (fun _ => Point3) eN.symm (Fin.cons u Q')) i0 i1 ∂piCube3 ((n - 2) + 1) := by
      funext u; rw [heq_Hu u, ← integral_piCube3_succ (hint_u_fn u)]
    rw [heq_o]; exact integrable_piCube3_succ hint_tr
  have hint_G1_o : Integrable (fun u : Point3 => ∫ v, eeG1 α u v ∂unifCube3) unifCube3 := hint_G1.integral_prod_left
  have hint_G2_o : Integrable (fun u : Point3 => ∫ v, eeG2 α u v ∂unifCube3) unifCube3 := hint_G2.integral_prod_left
  have hint_G3_o : Integrable (fun u : Point3 => ∫ v, eeG3 n α u v ∂unifCube3) unifCube3 := hint_G3.integral_prod_left
  have hint_G12_o : Integrable (fun u : Point3 => (∫ v, eeG1 α u v ∂unifCube3) + ∫ v, eeG2 α u v ∂unifCube3) unifCube3 :=
    hint_G1_o.add hint_G2_o
  have hint_G123_o : Integrable (fun u : Point3 => (∫ v, eeG1 α u v ∂unifCube3) + (∫ v, eeG2 α u v ∂unifCube3) + ∫ v, eeG3 n α u v ∂unifCube3) unifCube3 :=
    hint_G12_o.add hint_G3_o
  have htot := MeasureTheory.integral_mono hint_H_outer hint_G123_o hcomb_u
  rw [MeasureTheory.integral_add hint_G12_o hint_G3_o,
      MeasureTheory.integral_add hint_G1_o hint_G2_o] at htot
  have hsum_ub : (∫ u, ∫ v, eeH n α u v ∂unifCube3 ∂unifCube3) ≤ (2 * eeBdryErr n + eeInt81 n) / (n : ℝ) := by
    have := add_le_add (add_le_add hint_G1_ub hint_G2_ub) hint_G3_ub
    have hrhs : eeBdryErr n / (n : ℝ) + eeBdryErr n / (n : ℝ) + eeInt81 n / (n : ℝ) = (2 * eeBdryErr n + eeInt81 n) / (n : ℝ) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_ub hn_pos.le
  rwa [mul_div_cancel₀ _ hn_pos.ne'] at hmul

private theorem ee_tendsto :
    Tendsto eeF atTop (nhds ((∫ r in (0 : ℝ)..((43 : ℝ) / 50), f1b r) +
      (∫ s in (0 : ℝ)..((43 : ℝ) / 50), gBy s))) := by
  rw [← base_plus_bypass_identity]
  have hinv_lim : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hR0_lim : Tendsto (fun n : ℕ => eeR0 * (1 - 1 / (n : ℝ))) atTop (nhds eeR0) := by
    simpa using (tendsto_const_nhds (x := eeR0)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_lim)
  have hfac_lim : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ))) atTop (nhds (1 / 2)) := by
    have heq : ∀ᶠ n : ℕ in atTop, ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ)) = (1 - 1 / (n : ℝ)) / 2 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    have h0 : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) / 2) atTop (nhds ((1 - 0) / 2)) :=
      (tendsto_const_nhds.sub hinv_lim).div_const 2
    simpa using h0.congr' (heq.mono fun _ h => h.symm)
  have hbdry_lim : Tendsto eeBdryErr atTop (nhds 0) := by
    unfold eeBdryErr
    have hpow_lim : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun n : ℕ => 2 * eeR0 / (n : ℝ) ^ (1 / 3 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hpow_lim
    have h1 : Tendsto (fun n : ℕ => 1 - (1 - 2 * eeR0 / (n : ℝ) ^ (1 / 3 : ℝ)) ^ 3) atTop (nhds (1 - (1 - 0) ^ 3)) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds.sub hdiv).pow 3)
    simpa using (tendsto_const_nhds.mul h1).mul tendsto_const_nhds
  have hint81_lim : Tendsto eeInt81 atTop (nhds (∫ s in (0 : ℝ)..eeR0,
      4 * Real.pi * (eeR0 - s) * s ^ 2 * Real.exp (-cL * s ^ 3) * (1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2) ^ 4)) := by
    have hterm_lim : ∀ σ : Fin 4 → Fin 3,
        Tendsto (fun n : ℕ => ∫ s in (0 : ℝ)..eeR0, 4 * Real.pi * s ^ 2 * (eeR0 - s) * (1 - eeCSig σ * s ^ 3 / (n : ℝ)) ^ (n - 2))
          atTop (nhds (∫ s in (0 : ℝ)..eeR0, 4 * Real.pi * s ^ 2 * (eeR0 - s) * Real.exp (-eeCSig σ * s ^ 3))) := by
      intro σ
      simp_rw [intervalIntegral.integral_of_le (by unfold eeR0; norm_num : (0 : ℝ) ≤ eeR0)]
      have hshift : Tendsto (fun k : ℕ => ∫ s in Set.Ioc (0 : ℝ) eeR0,
          4 * Real.pi * s ^ 2 * (eeR0 - s) * (1 - eeCSig σ * s ^ 3 / ((k + 150 : ℕ) : ℝ)) ^ ((k + 150) - 2)) atTop
          (nhds (∫ s in Set.Ioc (0 : ℝ) eeR0, 4 * Real.pi * s ^ 2 * (eeR0 - s) * Real.exp (-eeCSig σ * s ^ 3))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => 4 * Real.pi * eeR0 ^ 3) ?_ ?_ ?_ ?_
        · intro k; exact (by fun_prop : Continuous fun s => 4 * Real.pi * s ^ 2 * (eeR0 - s) * (1 - eeCSig σ * s ^ 3 / ((k + 150 : ℕ) : ℝ)) ^ ((k + 150) - 2)).aestronglyMeasurable
        · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        · intro k
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          set n := k + 150
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hc_nn : 0 ≤ eeCSig σ := by
            unfold eeCSig; unfold cL v4R vol3DNum vol3DDen
            have : 0 ≤ ∑ j : Fin 4, if σ j = 2 then (2 : ℝ) else 1 := Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
            positivity [Real.pi_pos]
          have hc_le : eeCSig σ ≤ 2 := by
            unfold eeCSig; have h1 : cL ≤ 1.32 := by unfold cL; linarith [Real.pi_lt_d20]
            have h2 : v4R ≤ 0.06 := by unfold v4R vol3DNum vol3DDen; norm_num
            have h3 : (∑ j : Fin 4, if σ j = 2 then (2 : ℝ) else 1) ≤ 8 := by
              calc _ ≤ ∑ _j : Fin 4, (2 : ℝ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
                _ = 8 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
            have hv4_nn : 0 ≤ v4R := by unfold v4R vol3DNum vol3DDen; positivity
            nlinarith
          have hs3 : s ^ 3 ≤ 1 := by
            have h1 := pow_le_pow_left₀ hs.1.le hs.2 3
            have h2 : eeR0 ^ 3 ≤ 1 := by unfold eeR0; norm_num
            linarith
          have hcr : eeCSig σ * s ^ 3 / (n : ℝ) ≤ 1 := by
            rw [div_le_one hn_pos]; have : (150 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 150 ≤ n)
            nlinarith [hc_nn, hc_le, hs3]
          have hp_bd : 0 ≤ (1 - eeCSig σ * s ^ 3 / (n : ℝ)) ^ (n - 2) ∧ (1 - eeCSig σ * s ^ 3 / (n : ℝ)) ^ (n - 2) ≤ 1 :=
            ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith [div_nonneg (mul_nonneg hc_nn (pow_nonneg hs.1.le 3)) hn_pos.le])⟩
          have hpre_nn : 0 ≤ 4 * Real.pi * s ^ 2 * (eeR0 - s) := by
            have := Real.pi_pos; positivity [sub_nonneg.mpr hs.2]
          have hpre_le : 4 * Real.pi * s ^ 2 * (eeR0 - s) ≤ 4 * Real.pi * eeR0 ^ 3 := by
            have hs2 : s ^ 2 ≤ eeR0 ^ 2 := pow_le_pow_left₀ hs.1.le hs.2 2
            have hRs : eeR0 - s ≤ eeR0 := by linarith [hs.1]
            have heeR0_nn : 0 ≤ eeR0 := by unfold eeR0; norm_num
            have h1 : s ^ 2 * (eeR0 - s) ≤ eeR0 ^ 3 := by
              nlinarith [hs2, hRs, pow_nonneg hs.1.le 2, sub_nonneg.mpr hs.2, heeR0_nn]
            have h2 : 4 * Real.pi * s ^ 2 * (eeR0 - s) = (4 * Real.pi) * (s ^ 2 * (eeR0 - s)) := by ring
            rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
          rw [Real.norm_of_nonneg (mul_nonneg hpre_nn hp_bd.1)]
          nlinarith [hpre_nn, hpre_le, hp_bd.1, hp_bd.2]
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hc_nn : 0 ≤ eeCSig σ := by
            unfold eeCSig; unfold cL v4R vol3DNum vol3DDen
            have : 0 ≤ ∑ j : Fin 4, if σ j = 2 then (2 : ℝ) else 1 := Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
            positivity [Real.pi_pos]
          have hlim := tendsto_one_sub_div_pow_exp (c := eeCSig σ * s ^ 3) (mul_nonneg hc_nn (pow_nonneg hs.1.le 3)) 2
          have h1 : Tendsto (fun n : ℕ => 4 * Real.pi * s ^ 2 * (eeR0 - s) * (1 - eeCSig σ * s ^ 3 / (n : ℝ)) ^ (n - 2))
              atTop (nhds (4 * Real.pi * s ^ 2 * (eeR0 - s) * Real.exp (-eeCSig σ * s ^ 3))) :=
            tendsto_const_nhds.mul (by simpa [neg_mul] using hlim)
          exact h1.comp (tendsto_add_atTop_nat 150)
      exact (tendsto_add_atTop_iff_nat 150).mp hshift
    have hsum_lim : Tendsto eeInt81 atTop (nhds (∑ σ : Fin 4 → Fin 3,
        (∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1) *
          ∫ s in (0 : ℝ)..eeR0, 4 * Real.pi * s ^ 2 * (eeR0 - s) * Real.exp (-eeCSig σ * s ^ 3))) := by
      unfold eeInt81; apply tendsto_finset_sum_fun; intro σ _
      exact tendsto_const_nhds.mul (hterm_lim σ)
    have hident : (∑ σ : Fin 4 → Fin 3,
        (∏ s : Fin 4, if σ s = 2 then (-1 : ℝ) else 1) *
          ∫ s in (0 : ℝ)..eeR0, 4 * Real.pi * s ^ 2 * (eeR0 - s) * Real.exp (-eeCSig σ * s ^ 3)) =
        ∫ s in (0 : ℝ)..eeR0,
          4 * Real.pi * (eeR0 - s) * s ^ 2 * Real.exp (-cL * s ^ 3) * (1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2) ^ 4 := by
      simp_rw [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral_finset_sum_fun Finset.univ fun σ _ => Continuous.intervalIntegrable (by fun_prop) _ _]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hfact : (∑ σ : Fin 4 → Fin 3,
          (∏ j : Fin 4, if σ j = 2 then (-1 : ℝ) else 1) * Real.exp (-eeCSig σ * s ^ 3)) =
          Real.exp (-cL * s ^ 3) * (1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2) ^ 4 := by
        have hexp_split : ∀ σ : Fin 4 → Fin 3,
            Real.exp (-eeCSig σ * s ^ 3) =
              Real.exp (-cL * s ^ 3) * ∏ j : Fin 4, Real.exp (-(if σ j = 2 then (2 : ℝ) else 1) * v4R * s ^ 3) := by
          intro σ; unfold eeCSig
          rw [← Real.exp_sum, ← Real.exp_add]; congr 1
          simp_rw [neg_mul]
          rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_mul]; ring
        simp_rw [hexp_split]
        have hpull : (∑ σ : Fin 4 → Fin 3, (∏ j : Fin 4, if σ j = 2 then (-1 : ℝ) else 1) *
            (Real.exp (-cL * s ^ 3) * ∏ j : Fin 4, Real.exp (-(if σ j = 2 then (2 : ℝ) else 1) * v4R * s ^ 3))) =
            Real.exp (-cL * s ^ 3) * ∑ σ : Fin 4 → Fin 3, ∏ j : Fin 4,
              (if σ j = 2 then (-1 : ℝ) else 1) * Real.exp (-(if σ j = 2 then (2 : ℝ) else 1) * v4R * s ^ 3) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.prod_mul_distrib]; ring
        rw [hpull, ← Fintype.prod_sum (fun (_ : Fin 4) (t : Fin 3) =>
          (if t = 2 then (-1 : ℝ) else 1) * Real.exp (-(if t = 2 then (2 : ℝ) else 1) * v4R * s ^ 3))]
        congr 1
        have h1 : (∑ t : Fin 3,
            (if t = 2 then (-1 : ℝ) else 1) * Real.exp (-(if t = 2 then (2 : ℝ) else 1) * v4R * s ^ 3)) =
            1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2 := by
          rw [Fin.sum_univ_three]; simp only [Fin.reduceEq, ↓reduceIte, one_mul, neg_mul]
          have h2e : Real.exp (-(2 * v4R * s ^ 3)) = Real.exp (-(v4R * s ^ 3)) ^ 2 := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          rw [h2e]; ring
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
      calc (∑ σ : Fin 4 → Fin 3, (∏ j : Fin 4, if σ j = 2 then (-1 : ℝ) else 1) *
              (4 * Real.pi * s ^ 2 * (eeR0 - s) * Real.exp (-eeCSig σ * s ^ 3)))
          = 4 * Real.pi * s ^ 2 * (eeR0 - s) *
              ∑ σ : Fin 4 → Fin 3, (∏ j : Fin 4, if σ j = 2 then (-1 : ℝ) else 1) * Real.exp (-eeCSig σ * s ^ 3) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
        _ = 4 * Real.pi * (eeR0 - s) * s ^ 2 * Real.exp (-cL * s ^ 3) * (1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2) ^ 4 := by
            rw [hfact]; ring
    rwa [hident] at hsum_lim
  have hF_lim : Tendsto eeF atTop (nhds (eeR0 - (1 / 2 : ℝ) * (2 * 0 + ∫ s in (0 : ℝ)..eeR0,
      4 * Real.pi * (eeR0 - s) * s ^ 2 * Real.exp (-cL * s ^ 3) * (1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2) ^ 4))) := by
    unfold eeF
    exact hR0_lim.sub (hfac_lim.mul ((tendsto_const_nhds.mul hbdry_lim).add hint81_lim))
  have hsimp_lim : eeR0 - (1 / 2 : ℝ) * (2 * 0 + ∫ s in (0 : ℝ)..eeR0,
      4 * Real.pi * (eeR0 - s) * s ^ 2 * Real.exp (-cL * s ^ 3) * (1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2) ^ 4) =
      eeR0 - ∫ s in (0 : ℝ)..eeR0,
        2 * Real.pi * (eeR0 - s) * s ^ 2 * Real.exp (-cL * s ^ 3) * (1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2) ^ 4 := by
    rw [mul_zero, zero_add, ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun s _ => by ring
  rwa [hsimp_lim] at hF_lim


theorem edge_exclusion_liminf_ge :
    ∃ F : ℕ → ℝ,
      (∀ n : ℕ, 150 ≤ n →
        F n ≤ (∫ P, (∫ t in (0 : ℝ)..((43 : ℝ) / 50),
          ((compCount P (t / (n : ℝ) ^ (1 / 3 : ℝ)) : ℝ) - 1) / (n : ℝ)) ∂piCube3 n)) ∧
      Tendsto F atTop (nhds ((∫ r in (0 : ℝ)..((43 : ℝ) / 50), f1b r) +
        (∫ s in (0 : ℝ)..((43 : ℝ) / 50), gBy s))) := by
  refine ⟨eeF, ?_, ee_tendsto⟩
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set α : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hn_pos _
  have hα3 : α ^ 3 = (n : ℝ) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hα_ge5 : (5 : ℝ) ≤ α := by
    have h125 : (125 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 125 ≤ n)
    have hpow : (5 : ℝ) ^ 3 ≤ α ^ 3 := by linarith [hα3]
    nlinarith [sq_nonneg (α - 5)]
  have hR0_le : 2 * (eeR0 / α) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hα_pos]; unfold eeR0; linarith
  have hR0_le_third : 3 * (eeR0 / α) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hα_pos]; unfold eeR0; linarith
  have hmeas_edgeTerm : ∀ i j : Fin n, Measurable (fun P : Fin n → Point3 => eeEdgeTerm α P i j) := by
    intro i j
    by_cases hij : i = j
    · have : (fun P : Fin n → Point3 => eeEdgeTerm α P i j) = fun _ => 0 := by ext P; simp [eeEdgeTerm, hij]
      rw [this]; exact measurable_const
    · have hms_d : MeasurableSet {P : Fin n → Point3 | dist (P i) (P j) ≤ eeR0 / α} :=
        measurableSet_le ((continuous_apply i).dist (continuous_apply j)).measurable measurable_const
      have hms_l : MeasurableSet {P : Fin n → Point3 | emptyLune P i j} := by
        have : {P : Fin n → Point3 | emptyLune P i j} =
            ⋂ k : Fin n,
              (((fun P : Fin n → Point3 => dist (P i) (P k) - dist (P i) (P j)) ⁻¹' Iio 0) ∩
               ((fun P : Fin n → Point3 => dist (P k) (P j) - dist (P i) (P j)) ⁻¹' Iio 0))ᶜ := by
          ext P; unfold emptyLune
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff,
            Set.mem_preimage, Set.mem_Iio, sub_lt_zero]
        rw [this]
        exact MeasurableSet.iInter fun k =>
          ((measurableSet_Iio.preimage (((continuous_apply i).dist (continuous_apply k)).sub
              ((continuous_apply i).dist (continuous_apply j))).measurable).inter
           (measurableSet_Iio.preimage (((continuous_apply k).dist (continuous_apply j)).sub
              ((continuous_apply i).dist (continuous_apply j))).measurable)).compl
      have hms_b : MeasurableSet {P : Fin n → Point3 | no4Bypass P i j} := by
        have : {P : Fin n → Point3 | no4Bypass P i j} =
            ⋂ k : Fin n, ⋂ l : Fin n,
              (((fun P : Fin n → Point3 => dist (P i) (P k) - dist (P i) (P j)) ⁻¹' Iio 0) ∩
               ((fun P : Fin n → Point3 => dist (P k) (P l) - dist (P i) (P j)) ⁻¹' Iio 0) ∩
               ((fun P : Fin n → Point3 => dist (P l) (P j) - dist (P i) (P j)) ⁻¹' Iio 0))ᶜ := by
          ext P; unfold no4Bypass
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff,
            Set.mem_preimage, Set.mem_Iio, sub_lt_zero, and_assoc]
        rw [this]
        exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun l =>
          (((measurableSet_Iio.preimage (((continuous_apply i).dist (continuous_apply k)).sub
              ((continuous_apply i).dist (continuous_apply j))).measurable).inter
            (measurableSet_Iio.preimage (((continuous_apply k).dist (continuous_apply l)).sub
              ((continuous_apply i).dist (continuous_apply j))).measurable)).inter
           (measurableSet_Iio.preimage (((continuous_apply l).dist (continuous_apply j)).sub
              ((continuous_apply i).dist (continuous_apply j))).measurable)).compl
      have hms : MeasurableSet {P : Fin n → Point3 | i ≠ j ∧ dist (P i) (P j) ≤ eeR0 / α ∧ emptyLune P i j ∧ no4Bypass P i j} := by
        have : {P : Fin n → Point3 | i ≠ j ∧ dist (P i) (P j) ≤ eeR0 / α ∧ emptyLune P i j ∧ no4Bypass P i j} =
            {P | dist (P i) (P j) ≤ eeR0 / α} ∩ ({P | emptyLune P i j} ∩ {P | no4Bypass P i j}) := by
          ext P; simp [hij]
        rw [this]; exact hms_d.inter (hms_l.inter hms_b)
      exact Measurable.ite hms (continuous_const.sub (continuous_const.mul ((continuous_apply i).dist (continuous_apply j)))).measurable measurable_const
  have hint_edgeTerm : ∀ i j : Fin n, Integrable (fun P : Fin n → Point3 => eeEdgeTerm α P i j) (piCube3 n) := fun i j =>
    Integrable.mono' (integrable_const eeR0) (hmeas_edgeTerm i j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun P => by
        unfold eeEdgeTerm; split_ifs with h
        · rw [Real.norm_of_nonneg (by have := (le_div_iff₀' hα_pos).mp h.2.1; linarith)]
          linarith [mul_nonneg hα_pos.le (dist_nonneg (x := P i) (y := P j))]
        · simpa using (by unfold eeR0; norm_num : (0 : ℝ) ≤ eeR0))
  have hpw_int : ∀ P : Fin n → Point3,
      eeR0 * (1 - 1 / (n : ℝ)) - (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n, eeEdgeTerm α P i j ≤
      ∫ t in (0 : ℝ)..eeR0, ((compCount P (t / α) : ℝ) - 1) / (n : ℝ) := by
    intro P
    have hcomp_ge : ∀ t ∈ Set.Icc (0 : ℝ) eeR0,
        (1 - 1 / (n : ℝ)) - (1 / (2 * (n : ℝ))) *
          (∑ i : Fin n, ∑ j : Fin n,
            if i ≠ j ∧ dist (P i) (P j) ≤ t / α ∧ emptyLune P i j ∧ no4Bypass P i j
            then (1 : ℝ) else 0) ≤
        ((compCount P (t / α) : ℝ) - 1) / (n : ℝ) := by
      intro t _
      set S : ℝ := ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ dist (P i) (P j) ≤ t / α ∧ emptyLune P i j ∧ no4Bypass P i j
        then (1 : ℝ) else 0
      have h1 : (n : ℝ) - ((1 : ℝ) / 2) * S ≤ (compCount P (t / α) : ℝ) :=
        compCount_ge_edge_exclusion (by omega) P (t / α)
      have h2 : (((n : ℝ) - 1) - ((1 : ℝ) / 2) * S) / (n : ℝ) ≤ ((compCount P (t / α) : ℝ) - 1) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      convert h2 using 1; field_simp [hn_pos.ne']
    have hint_cc : IntervalIntegrable (fun t : ℝ => ((compCount P (t / α) : ℝ) - 1) / (n : ℝ)) volume 0 eeR0 := by
      have hanti : Antitone (fun t : ℝ => ((compCount P (t / α) : ℝ) - 1) / (n : ℝ)) := by
        intro t1 t2 h12
        apply div_le_div_of_nonneg_right _ hn_pos.le
        have hle_g : geoGraph P (t1 / α) ≤ geoGraph P (t2 / α) := fun u v huv =>
          ⟨huv.1, le_trans huv.2 (div_le_div_of_nonneg_right h12 hα_pos.le)⟩
        have hsurj : Function.Surjective (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle_g)) :=
          fun C => ⟨(geoGraph P (t1 / α)).connectedComponentMk C.exists_rep.choose, by
            rw [SimpleGraph.ConnectedComponent.map_mk]; exact C.exists_rep.choose_spec⟩
        have : (compCount P (t2 / α) : ℝ) ≤ (compCount P (t1 / α) : ℝ) :=
          Nat.cast_le.mpr (Fintype.card_le_of_surjective _ hsurj)
        linarith
      exact hanti.intervalIntegrable
    have hint_edge : ∀ i j : Fin n, IntervalIntegrable
        (fun t : ℝ => if i ≠ j ∧ dist (P i) (P j) ≤ t / α ∧ emptyLune P i j ∧ no4Bypass P i j
          then (1 : ℝ) else 0) volume 0 eeR0 := by
      intro i j
      have hms : MeasurableSet {t : ℝ | i ≠ j ∧ dist (P i) (P j) ≤ t / α ∧ emptyLune P i j ∧ no4Bypass P i j} := by
        by_cases h : i ≠ j ∧ emptyLune P i j ∧ no4Bypass P i j
        · have : {t : ℝ | i ≠ j ∧ dist (P i) (P j) ≤ t / α ∧ emptyLune P i j ∧ no4Bypass P i j} =
              Set.Ici (α * dist (P i) (P j)) := by
            ext t; simp [h, le_div_iff₀ hα_pos, mul_comm]
          rw [this]; exact measurableSet_Ici
        · have : {t : ℝ | i ≠ j ∧ dist (P i) (P j) ≤ t / α ∧ emptyLune P i j ∧ no4Bypass P i j} = ∅ := by
            ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro ht; exact h ⟨ht.1, ht.2.2.1, ht.2.2.2⟩
          rw [this]; exact MeasurableSet.empty
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by unfold eeR0; norm_num)]
      exact Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
        (Measurable.ite hms measurable_const measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => by split_ifs <;> norm_num)
    have hint_lhs : IntervalIntegrable (fun t : ℝ =>
        (1 - 1 / (n : ℝ)) - (1 / (2 * (n : ℝ))) *
          (∑ i : Fin n, ∑ j : Fin n,
            if i ≠ j ∧ dist (P i) (P j) ≤ t / α ∧ emptyLune P i j ∧ no4Bypass P i j
            then (1 : ℝ) else 0)) volume 0 eeR0 :=
      intervalIntegrable_const.sub ((intervalIntegrable_finset_sum_fun Finset.univ fun i _ =>
        intervalIntegrable_finset_sum_fun Finset.univ fun j _ => hint_edge i j).const_mul _)
    have hmono := intervalIntegral.integral_mono_on (by unfold eeR0; norm_num) hint_lhs hint_cc hcomp_ge
    rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((intervalIntegrable_finset_sum_fun Finset.univ fun i _ =>
            intervalIntegrable_finset_sum_fun Finset.univ fun j _ => hint_edge i j).const_mul _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul,
        intervalIntegral_finset_sum_fun Finset.univ fun i _ =>
          intervalIntegrable_finset_sum_fun Finset.univ fun j _ => hint_edge i j] at hmono
    have heval_ij : ∀ i j : Fin n,
        (∫ t in (0 : ℝ)..eeR0,
          if i ≠ j ∧ dist (P i) (P j) ≤ t / α ∧ emptyLune P i j ∧ no4Bypass P i j then (1 : ℝ) else 0) =
        eeEdgeTerm α P i j := by
      intro i j; unfold eeEdgeTerm
      by_cases hbase : i ≠ j ∧ emptyLune P i j ∧ no4Bypass P i j
      · by_cases hd : dist (P i) (P j) ≤ eeR0 / α
        · have hd' : α * dist (P i) (P j) ≤ eeR0 := by rwa [le_div_iff₀' hα_pos] at hd
          have hcond : i ≠ j ∧ dist (P i) (P j) ≤ eeR0 / α ∧ emptyLune P i j ∧ no4Bypass P i j :=
            ⟨hbase.1, hd, hbase.2.1, hbase.2.2⟩
          rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
          rw [intervalIntegral.integral_of_le (by unfold eeR0; norm_num)]
          have hind : ∀ t : ℝ, (if i ≠ j ∧ dist (P i) (P j) ≤ t / α ∧ emptyLune P i j ∧ no4Bypass P i j
              then (1 : ℝ) else 0) = Set.indicator (Set.Ici (α * dist (P i) (P j))) (fun _ => (1 : ℝ)) t := by
            intro t; unfold Set.indicator; split_ifs with h1 h2 h2
            · rfl
            · exact absurd ((le_div_iff₀' hα_pos).mp h1.2.1) h2
            · exact absurd ⟨hbase.1, (le_div_iff₀' hα_pos).mpr h2, hbase.2.1, hbase.2.2⟩ h1
            · rfl
          simp_rw [hind]
          rw [MeasureTheory.integral_indicator measurableSet_Ici, MeasureTheory.setIntegral_const,
              smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply measurableSet_Ici]
          have hvol : volume (Set.Ici (α * dist (P i) (P j)) ∩ Set.Ioc 0 eeR0) =
              ENNReal.ofReal (eeR0 - α * dist (P i) (P j)) := by
            by_cases h0 : α * dist (P i) (P j) = 0
            · rw [h0, sub_zero]
              have hs : Set.Ici (0 : ℝ) ∩ Set.Ioc 0 eeR0 = Set.Ioc 0 eeR0 :=
                Set.inter_eq_right.mpr fun x hx => hx.1.le
              rw [hs, Real.volume_Ioc, sub_zero]
            · have hpos : 0 < α * dist (P i) (P j) := lt_of_le_of_ne (mul_nonneg hα_pos.le dist_nonneg) (Ne.symm h0)
              have hs : Set.Ici (α * dist (P i) (P j)) ∩ Set.Ioc 0 eeR0 = Set.Icc (α * dist (P i) (P j)) eeR0 := by
                ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
                exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, lt_of_lt_of_le hpos h1, h2⟩⟩
              rw [hs, Real.volume_Icc]
          rw [hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hd')]
        · have hnot : ¬ (i ≠ j ∧ dist (P i) (P j) ≤ eeR0 / α ∧ emptyLune P i j ∧ no4Bypass P i j) :=
            fun h => hd h.2.1
          rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
          rw [intervalIntegral.integral_of_le (by unfold eeR0; norm_num)]
          apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
          intro t ht
          exact ite_eq_right_iff.mpr fun h =>
            absurd (le_trans h.2.1 (div_le_div_of_nonneg_right ht.2 hα_pos.le)) hd
      · have hnot : ¬ (i ≠ j ∧ dist (P i) (P j) ≤ eeR0 / α ∧ emptyLune P i j ∧ no4Bypass P i j) :=
          fun h => hbase ⟨h.1, h.2.2.1, h.2.2.2⟩
        rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
        have h0 : ∀ t : ℝ, (if i ≠ j ∧ dist (P i) (P j) ≤ t / α ∧ emptyLune P i j ∧ no4Bypass P i j
            then (1 : ℝ) else 0) = 0 := fun t =>
          ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.2.1, h.2.2.2⟩ hbase
        simp_rw [h0]; simp
    have hsum_eq : (∑ i : Fin n, ∫ t in (0 : ℝ)..eeR0, ∑ j : Fin n,
        if i ≠ j ∧ dist (P i) (P j) ≤ t / α ∧ emptyLune P i j ∧ no4Bypass P i j then (1 : ℝ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, eeEdgeTerm α P i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral_finset_sum_fun Finset.univ fun j _ => hint_edge i j]
      exact Finset.sum_congr rfl fun j _ => heval_ij i j
    rw [hsum_eq] at hmono; exact hmono
  have hint_ee_sum : Integrable (fun P : Fin n → Point3 => ∑ i : Fin n, ∑ j : Fin n, eeEdgeTerm α P i j) (piCube3 n) :=
    integrable_finset_sum_fun Finset.univ fun i _ => integrable_finset_sum_fun Finset.univ fun j _ => hint_edgeTerm i j
  have hint_lhs_outer : Integrable (fun P : Fin n → Point3 =>
      eeR0 * (1 - 1 / (n : ℝ)) - (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n, eeEdgeTerm α P i j) (piCube3 n) :=
    (integrable_const _).sub (hint_ee_sum.const_mul _)
  have hmain := MeasureTheory.integral_mono hint_lhs_outer
    (integrable_compCount_interval (by omega) (by unfold eeR0; norm_num)) hpw_int
  rw [MeasureTheory.integral_sub (integrable_const _) (hint_ee_sum.const_mul _),
      MeasureTheory.integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      MeasureTheory.integral_const_mul,
      integral_finset_sum_fun Finset.univ fun i _ => integrable_finset_sum_fun Finset.univ fun j _ => hint_edgeTerm i j] at hmain
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have hsym : ∀ i j : Fin n, i ≠ j →
      (∫ P, eeEdgeTerm α P i j ∂piCube3 n) = ∫ P, eeEdgeTerm α P i0 i1 ∂piCube3 n := by
    intro i j hij
    let σ1 := Equiv.swap i0 i
    let σ := σ1.trans (Equiv.swap (σ1 i1) j)
    have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have hσ0 : σ i0 = i := by
      dsimp only [σ, σ1]
      have hne1 : i ≠ Equiv.swap i0 i i1 := by
        intro he; have := congrArg (Equiv.swap i0 i) he; simp at this; exact hne01 this
      simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne1 hij]
    have hσ1 : σ i1 = j := by dsimp only [σ, σ1]; simp [Equiv.swap_apply_left]
    rw [← integral_piCube3_perm σ (fun P => eeEdgeTerm α P i0 i1)]
    congr 1; funext P; unfold eeEdgeTerm; dsimp only
    have hlune_iff : emptyLune (fun k => P (σ k)) i0 i1 ↔ emptyLune P i j := by
      unfold emptyLune; dsimp only; rw [hσ0, hσ1]
      exact ⟨fun h k => by simpa using h (σ.symm k), fun h k => h (σ k)⟩
    have hbyp_iff : no4Bypass (fun k => P (σ k)) i0 i1 ↔ no4Bypass P i j := by
      unfold no4Bypass; dsimp only; rw [hσ0, hσ1]
      exact ⟨fun h k l => by simpa using h (σ.symm k) (σ.symm l), fun h k l => h (σ k) (σ l)⟩
    by_cases hc : dist (P i) (P j) ≤ eeR0 / α ∧ emptyLune P i j ∧ no4Bypass P i j
    · trans (eeR0 - α * dist (P i) (P j))
      · exact ite_eq_left_iff.mpr fun h => absurd ⟨hij, hc.1, hc.2.1, hc.2.2⟩ h
      · symm; rw [ite_eq_left_iff.mpr fun h => absurd ⟨hne01, by rw [hσ0, hσ1]; exact hc.1, hlune_iff.mpr hc.2.1, hbyp_iff.mpr hc.2.2⟩ h,
          hσ0, hσ1]
    · trans (0 : ℝ)
      · exact ite_eq_right_iff.mpr fun h => absurd ⟨h.2.1, h.2.2.1, h.2.2.2⟩ hc
      · exact (ite_eq_right_iff.mpr fun h => absurd ⟨by have h1 := h.2.1; rwa [hσ0, hσ1] at h1,
          hlune_iff.mp h.2.2.1, hbyp_iff.mp h.2.2.2⟩ hc).symm
  have hsum_sym : (∑ i : Fin n, ∫ P, ∑ j : Fin n, eeEdgeTerm α P i j ∂piCube3 n) =
      ((n * (n - 1) : ℕ) : ℝ) * ∫ P, eeEdgeTerm α P i0 i1 ∂piCube3 n := by
    have h1 : (∑ i : Fin n, ∫ P, ∑ j : Fin n, eeEdgeTerm α P i j ∂piCube3 n) =
        ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then ∫ P, eeEdgeTerm α P i0 i1 ∂piCube3 n else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum_fun Finset.univ fun j _ => hint_edgeTerm i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp [eeEdgeTerm]
      · simp [hij, hsym i j hij]
    rw [h1]
    have hinner : ∀ i : Fin n, (∑ j : Fin n, if i ≠ j then ∫ P, eeEdgeTerm α P i0 i1 ∂piCube3 n else 0) =
        ((n - 1 : ℕ) : ℝ) * ∫ P, eeEdgeTerm α P i0 i1 ∂piCube3 n := by
      intro i
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1; norm_cast
      have hcard : (Finset.univ.filter fun j : Fin n => i ≠ j).card = (Finset.univ.erase i).card := by
        congr 1; ext j; simp [ne_comm]
      rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hsum_sym] at hmain
  have h01_bound := ee_h01_bound hn hmeas_edgeTerm hint_edgeTerm
  have hfin_step : eeF n ≤ eeR0 * (1 - 1 / (n : ℝ)) -
      1 / (2 * (n : ℝ)) * (((n * (n - 1) : ℕ) : ℝ) * ∫ P, eeEdgeTerm α P i0 i1 ∂piCube3 n) := by
    unfold eeF
    have hfactor : 1 / (2 * (n : ℝ)) * (((n * (n - 1) : ℕ) : ℝ) * ∫ P, eeEdgeTerm α P i0 i1 ∂piCube3 n) =
        ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ)) * ((n : ℝ) * ∫ P, eeEdgeTerm α P i0 i1 ∂piCube3 n) := by
      push_cast; field_simp [hn_pos.ne']
    rw [hfactor]
    have hmul := mul_le_mul_of_nonneg_left h01_bound (by positivity : 0 ≤ ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ)))
    linarith
  exact le_trans hfin_step hmain


theorem c109b_lower_bound_main
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Point3)
    (hmeas : ∀ k, Measurable (X k))
    (hindep : ProbabilityTheory.iIndepFun X μ)
    (hunif : ∀ k, Measure.map (X k) μ = volume.restrict unitCube3)
    (c : ℝ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => mstLen (fun i : Fin n => X i.1 ω) / (n : ℝ) ^ (2 / 3 : ℝ))
      atTop (nhds c)) :
    (6390 : ℝ) / 10000 < c := by
  have hE_lim := tendsto_integral_mstLen_div μ X hmeas hunif c hlim
  obtain ⟨F, hF_le, hF_lim⟩ := edge_exclusion_liminf_ge
  obtain ⟨G, hG_le, hG_lim⟩ := isolated_liminf_ge
  have hFG_le : ∀ᶠ n : ℕ in atTop,
      F n + G n ≤ ∫ ω, mstLen (fun i : Fin n => X i.1 ω) / (n : ℝ) ^ (2 / 3 : ℝ) ∂μ := by
    filter_upwards [Filter.eventually_ge_atTop 150] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    set α : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos hn_pos _
    have hE_eq : (∫ ω, mstLen (fun i : Fin n => X i.1 ω) / (n : ℝ) ^ (2 / 3 : ℝ) ∂μ) =
        ∫ P, mstLen P / (n : ℝ) ^ (2 / 3 : ℝ) ∂piCube3 n := by
      have hcont := (mstLen_continuous n (by omega)).div_const ((n : ℝ) ^ (2 / 3 : ℝ))
      exact integral_iid_eq_piCube3 μ X hmeas hindep hunif n hcont.stronglyMeasurable
    rw [hE_eq]
    have hpw : ∀ P : Fin n → Point3,
        (∫ t in (0 : ℝ)..((43 : ℝ) / 50), ((compCount P (t / α) : ℝ) - 1) / (n : ℝ)) +
        (∫ t in ((43 : ℝ) / 50)..((103 : ℝ) / 50), ((compCount P (t / α) : ℝ) - 1) / (n : ℝ)) ≤
        mstLen P / (n : ℝ) ^ (2 / 3 : ℝ) := by
      intro P
      have hanti : Antitone (fun t : ℝ => ((compCount P (t / α) : ℝ) - 1) / (n : ℝ)) := by
        intro t1 t2 h12
        apply div_le_div_of_nonneg_right _ hn_pos.le
        have hle_g : geoGraph P (t1 / α) ≤ geoGraph P (t2 / α) := fun u v huv =>
          ⟨huv.1, le_trans huv.2 (div_le_div_of_nonneg_right h12 hα_pos.le)⟩
        have hsurj : Function.Surjective (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle_g)) :=
          fun C => ⟨(geoGraph P (t1 / α)).connectedComponentMk C.exists_rep.choose, by
            rw [SimpleGraph.ConnectedComponent.map_mk]; exact C.exists_rep.choose_spec⟩
        have : (compCount P (t2 / α) : ℝ) ≤ (compCount P (t1 / α) : ℝ) :=
          Nat.cast_le.mpr (Fintype.card_le_of_surjective _ hsurj)
        linarith
      rw [intervalIntegral.integral_add_adjacent_intervals hanti.intervalIntegrable hanti.intervalIntegrable]
      have hscale : (∫ t in (0 : ℝ)..((103 : ℝ) / 50), ((compCount P (t / α) : ℝ) - 1) / (n : ℝ)) =
          (∫ r in (0 : ℝ)..(((103 : ℝ) / 50) / α), ((compCount P r : ℝ) - 1)) / (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [intervalIntegral.integral_div]
        have hcomp := intervalIntegral.integral_comp_div (f := fun r : ℝ => (compCount P r : ℝ) - 1)
          (a := (0 : ℝ)) (b := ((103 : ℝ) / 50)) (c := α)
        simp only [zero_div, smul_eq_mul] at hcomp
        rw [hcomp hα_pos.ne', mul_div_assoc]
        have hpow : α / (n : ℝ) = 1 / (n : ℝ) ^ (2 / 3 : ℝ) := by
          dsimp only [α]
          have h1 : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have h23 : (n : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          field_simp [hn_pos.ne', h23]; linarith
        rw [div_eq_mul_inv, mul_comm _ ((n : ℝ)⁻¹), ← mul_assoc, ← div_eq_mul_inv, hpow]; ring
      rw [hscale]
      exact div_le_div_of_nonneg_right
        (kruskal_integral_le_mstLen (by omega) P (by positivity))
        (Real.rpow_pos_of_pos hn_pos _).le
    have hint1 := integrable_compCount_interval (n := n) (by omega) (α := α) (by norm_num : (0 : ℝ) ≤ 43 / 50)
    have hint2 := integrable_compCount_interval (n := n) (by omega) (α := α) (by norm_num : (43 : ℝ) / 50 ≤ 103 / 50)
    have hint_mst : Integrable (fun P : Fin n → Point3 => mstLen P / (n : ℝ) ^ (2 / 3 : ℝ)) (piCube3 n) := by
      have hae : ∀ᵐ P ∂piCube3 n, ∀ i : Fin n, P i ∈ unitCube3 := by
        have h1 : {P : Fin n → Point3 | ∀ i : Fin n, P i ∈ unitCube3} = Set.univ.pi (fun _ => unitCube3) := by
          ext P; simp
        rw [ae_iff]
        have hc : {P : Fin n → Point3 | ¬ ∀ i : Fin n, P i ∈ unitCube3} = (Set.univ.pi (fun _ : Fin n => unitCube3))ᶜ := by
          ext P; simp
        rw [hc, measure_compl (MeasurableSet.univ_pi fun _ => unitCube3_measurableSet) (measure_ne_top _ _),
            measure_univ, piCube3, Measure.pi_pi]
        simp [unifCube3, volume_unitCube3]
      refine Integrable.mono' (integrable_const (26 : ℝ))
        ((mstLen_continuous n (by omega)).div_const _).aestronglyMeasurable ?_
      filter_upwards [hae] with P hP
      have hden_pos : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      rw [Real.norm_of_nonneg (div_nonneg (mstLen_nonneg _) hden_pos.le), div_le_iff₀ hden_pos]
      exact mstLen_unitCube3_le (by omega) P hP
    have hkrus_int : (∫ P, (∫ t in (0 : ℝ)..((43 : ℝ) / 50), ((compCount P (t / α) : ℝ) - 1) / (n : ℝ)) ∂piCube3 n) +
        (∫ P, (∫ t in ((43 : ℝ) / 50)..((103 : ℝ) / 50), ((compCount P (t / α) : ℝ) - 1) / (n : ℝ)) ∂piCube3 n) ≤
        ∫ P, mstLen P / (n : ℝ) ^ (2 / 3 : ℝ) ∂piCube3 n := by
      have hint12 : Integrable (fun P : Fin n → Point3 =>
          (∫ t in (0 : ℝ)..((43 : ℝ) / 50), ((compCount P (t / α) : ℝ) - 1) / (n : ℝ)) +
          (∫ t in ((43 : ℝ) / 50)..((103 : ℝ) / 50), ((compCount P (t / α) : ℝ) - 1) / (n : ℝ))) (piCube3 n) :=
        hint1.add hint2
      rw [← MeasureTheory.integral_add hint1 hint2]
      exact MeasureTheory.integral_mono hint12 hint_mst hpw
    linarith [hF_le n (by omega), hG_le n hn]
  have hc_ge :
      ((∫ r in (0 : ℝ)..((43 : ℝ) / 50), f1b r) + (∫ s in (0 : ℝ)..((43 : ℝ) / 50), gBy s)) +
      (∫ r in ((43 : ℝ) / 50)..((103 : ℝ) / 50),
        (Real.exp (-V1 * r ^ 3) + k2Discretized r + k3Discretized r)) ≤ c :=
    le_of_tendsto_of_tendsto (hF_lim.add hG_lim) hE_lim hFG_le
  linarith [base_integral_lb, bypass_integral_lb, iso_integral_lb, cert_total_gt_6390]

end Poisson109b
