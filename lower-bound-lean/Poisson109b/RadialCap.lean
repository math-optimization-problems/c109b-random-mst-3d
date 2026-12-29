module

public import Poisson109b.Volumes3D
public import Poisson109b.BypassBoxes
public import Poisson109b.CertSound
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace Poisson109b

open MeasureTheory Set Filter Finset
open scoped Classical ENNReal


theorem integral_radial_closedBall {R : ℝ} (hR : 0 ≤ R) {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc 0 R, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc 0 R))
    (hgR : g R = 0) :
    (∫ w in Metric.closedBall (0 : Point3) R, g ‖w‖) =
      ∫ t in (0 : ℝ)..R, 4 * Real.pi * t ^ 2 * g t := by
  have hftc : ∀ w ∈ Metric.closedBall (0 : Point3) R,
      g ‖w‖ = ∫ t in Set.Ioc 0 R, (if ‖w‖ ≤ t then -g' t else 0) := by
    intro w hw
    have hw_le : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
    have hsub : Set.uIcc ‖w‖ R ⊆ Set.Icc 0 R := by
      rw [Set.uIcc_of_le hw_le]; exact Set.Icc_subset_Icc hw_nn le_rfl
    have hint1 : IntervalIntegrable g' volume ‖w‖ R :=
      (hg'_cont.mono (by rw [Set.Icc_subset_Icc_iff hw_le]; exact ⟨hw_nn, le_rfl⟩)).intervalIntegrable_of_Icc hw_le
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hg t (hsub ht)) hint1
    rw [hgR, zero_sub] at h1
    have h2 : g ‖w‖ = ∫ t in ‖w‖..R, -g' t := by
      rw [intervalIntegral.integral_neg]; linarith
    rw [h2, intervalIntegral.integral_of_le hw_le]
    have hind : (fun t : ℝ => if ‖w‖ ≤ t then -g' t else 0) =
        Set.indicator (Set.Ici ‖w‖) (fun t => -g' t) := by
      ext t; simp [Set.indicator]
    rw [hind, MeasureTheory.integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici]
    have hinter : Set.Ici ‖w‖ ∩ Set.Ioc 0 R = Set.Ioc ‖w‖ R ∪ (if ‖w‖ = 0 then ∅ else if ‖w‖ ≤ R then {‖w‖} else ∅) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_union]
      by_cases h0 : ‖w‖ = 0
      · simp only [h0, ↓reduceIte, Set.mem_empty_iff_false, or_false]
        exact ⟨fun h => h.2, fun h => ⟨le_of_lt h.1, h⟩⟩
      · simp only [h0, ↓reduceIte, hw_le, Set.mem_singleton_iff]
        have hpos : 0 < ‖w‖ := lt_of_le_of_ne hw_nn (Ne.symm h0)
        constructor
        · rintro ⟨h1, _, h3⟩
          rcases eq_or_lt_of_le h1 with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl ⟨hlt, h3⟩
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨le_of_lt h1, lt_trans hpos h1, h2⟩
          · exact ⟨le_rfl, hpos, hw_le⟩
    have hae : (Set.Ici ‖w‖ ∩ Set.Ioc 0 R : Set ℝ) =ᵐ[volume] Set.Ioc ‖w‖ R := by
      rw [hinter]
      by_cases h0 : ‖w‖ = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, hw_le]
        exact MeasureTheory.union_ae_eq_left_of_ae_eq_empty (by simp [MeasureTheory.ae_eq_empty])
    rw [Measure.restrict_congr_set hae]
  have hbound_g' : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 R, ‖g' t‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg'_cont.norm).bddAbove
    refine ⟨max M 0, le_max_right _ _, fun t ht => le_trans (hM ⟨t, ht, rfl⟩) (le_max_left _ _)⟩
  obtain ⟨M, hM_nn, hM⟩ := hbound_g'
  let μB : Measure Point3 := volume.restrict (Metric.closedBall (0 : Point3) R)
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 R)
  have : IsFiniteMeasure μB := by
    constructor
    rw [Measure.restrict_apply_univ, volume_closedBall_point3 _ hR]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μI := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let F : Point3 → ℝ → ℝ := fun w t => if ‖w‖ ≤ t then -g' t else 0
  have hF_int : Integrable (Function.uncurry F) (μB.prod μI) := by
    have hmeas_set : MeasurableSet {p : Point3 × ℝ | ‖p.1‖ ≤ p.2} :=
      measurableSet_le (continuous_norm.comp continuous_fst).measurable continuous_snd.measurable
    have hg'_ae : AEStronglyMeasurable (fun p : Point3 × ℝ => -g' p.2) (μB.prod μI) := by
      have h1 : AEStronglyMeasurable (fun t : ℝ => -g' t) μI :=
        (hg'_cont.neg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact h1.comp_snd
    have hF_ae : AEStronglyMeasurable (Function.uncurry F) (μB.prod μI) := by
      have hpw : Function.uncurry F = Set.piecewise {p : Point3 × ℝ | ‖p.1‖ ≤ p.2}
          (fun p : Point3 × ℝ => -g' p.2) (fun _ => 0) := by
        ext p; simp [Function.uncurry, F, Set.piecewise]
      rw [hpw]
      exact AEStronglyMeasurable.piecewise hmeas_set.nullMeasurableSet
        hg'_ae.restrict aestronglyMeasurable_const
    refine Integrable.mono' (integrable_const M) hF_ae ?_
    have hae_snd : ∀ᵐ p : Point3 × ℝ ∂(μB.prod μI), p.2 ∈ Set.Ioc 0 R := by
      have h0 : (μB.prod μI) (Set.univ ×ˢ (Set.Ioc 0 R)ᶜ) = 0 := by
        rw [Measure.prod_prod, Measure.restrict_apply_univ]
        have hcomp : μI (Set.Ioc 0 R)ᶜ = 0 := by
          dsimp only [μI]; rw [Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty]
        rw [hcomp, mul_zero]
      rw [ae_iff]
      refine measure_mono_null (fun p hp => ?_) h0
      exact Set.mem_prod.mpr ⟨Set.mem_univ _, hp⟩
    filter_upwards [hae_snd] with p hp
    dsimp only [Function.uncurry, F]
    split_ifs
    · rw [norm_neg]; exact hM p.2 (Set.Ioc_subset_Icc_self hp)
    · simpa using hM_nn
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hlhs_eq : (∫ w in Metric.closedBall (0 : Point3) R, g ‖w‖) =
      ∫ w, (∫ t, F w t ∂μI) ∂μB := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_closedBall
    intro w hw; exact hftc w hw
  rw [hlhs_eq, hswap]
  have hinner : ∀ t ∈ Set.Ioc 0 R,
      (∫ w, F w t ∂μB) = -g' t * ((4 * Real.pi / 3) * t ^ 3) := by
    intro t ht
    have ht_nn : 0 ≤ t := le_of_lt ht.1
    have hind : (fun w : Point3 => F w t) =
        Set.indicator (Metric.closedBall (0 : Point3) t) (fun _ => -g' t) := by
      ext w; simp [F, Set.indicator, Metric.mem_closedBall, dist_zero_right]
    rw [hind, MeasureTheory.integral_indicator measurableSet_closedBall,
        MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
    dsimp only [μB]
    rw [Measure.restrict_apply measurableSet_closedBall]
    have hsub : Metric.closedBall (0 : Point3) t ∩ Metric.closedBall (0 : Point3) R =
        Metric.closedBall (0 : Point3) t :=
      Set.inter_eq_left.mpr (Metric.closedBall_subset_closedBall ht.2)
    rw [hsub, volume_closedBall_point3 _ ht_nn,
        ENNReal.toReal_ofReal (by positivity [Real.pi_pos]), mul_comm]
  have hrhs_eq : (∫ t, (∫ w, F w t ∂μB) ∂μI) =
      ∫ t in (0 : ℝ)..R, (-g' t) * ((4 * Real.pi / 3) * t ^ 3) := by
    rw [intervalIntegral.integral_of_le hR]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner
  rw [hrhs_eq]
  have huv := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := R)
    (u := fun t => (4 * Real.pi / 3) * t ^ 3)
    (u' := fun t => 4 * Real.pi * t ^ 2)
    (v := g) (v' := g')
    (fun t _ => by
      have := (hasDerivAt_pow 3 t).const_mul (4 * Real.pi / 3)
      convert this using 1; ring)
    (fun t ht => hg t (by rwa [Set.uIcc_of_le hR] at ht))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hg'_cont.intervalIntegrable_of_Icc hR)
  rw [hgR] at huv
  have h0 : (4 * Real.pi / 3) * (0 : ℝ) ^ 3 * g 0 = 0 := by ring
  have hR0 : (4 * Real.pi / 3) * R ^ 3 * 0 = 0 := by ring
  have hneg : (∫ t in (0 : ℝ)..R, (-g' t) * ((4 * Real.pi / 3) * t ^ 3)) =
      -(∫ t in (0 : ℝ)..R, ((4 * Real.pi / 3) * t ^ 3) * g' t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hneg, huv, h0, hR0]
  ring


def ballCap (R c : ℝ) : Set Point3 :=
  {z : Point3 | ‖z‖ ≤ R ∧ z 0 < c * ‖z‖}

theorem ballCap_measurableSet (R c : ℝ) : MeasurableSet (ballCap R c) :=
  (measurableSet_le continuous_norm.measurable measurable_const).inter
    (measurableSet_lt (EuclideanSpace.proj 0).continuous.measurable
      (continuous_const.mul continuous_norm).measurable)

private lemma volume_ballCap_nonneg {R c : ℝ} (hR : 0 ≤ R) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    volume (ballCap R c) = ENNReal.ofReal (((1 + c) / 2) * ((4 * Real.pi / 3) * R ^ 3)) := by
  by_cases hR0 : R = 0
  · subst hR0
    have hempty : ballCap 0 c = ∅ := by
      ext z; simp only [ballCap, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hz
      have hz0 : z = 0 := norm_le_zero_iff.mp hz
      subst hz0; simp
    rw [hempty, measure_empty]; simp
  have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  let S : Set (ℝ × Point2) := point3ToR1R2.symm ⁻¹' ballCap R c
  have hS_meas : MeasurableSet S := point3ToR1R2.symm.measurable (ballCap_measurableSet R c)
  have hvol_eq : volume (ballCap R c) = (volume.prod volume) S := by
    have h1 := point3ToR1R2_measurePreserving.measure_preimage_equiv S
    have hpre : point3ToR1R2 ⁻¹' S = ballCap R c := by
      ext z; simp [S]
    rwa [hpre] at h1
  rw [hvol_eq, Measure.prod_apply hS_meas]
  have hp0 : ∀ (x : ℝ) (y : Point2), (point3ToR1R2.symm (x, y)) 0 = x := by
    intro x y
    have h := congrArg Prod.fst (point3ToR1R2.apply_symm_apply (x, y))
    rw [point3ToR1R2_apply] at h; exact h
  have hp1 : ∀ (x : ℝ) (y : Point2), (point3ToR1R2.symm (x, y)) 1 = y 0 := by
    intro x y
    have h := congrArg (fun p : ℝ × Point2 => p.2 0) (point3ToR1R2.apply_symm_apply (x, y))
    rw [point3ToR1R2_apply] at h; exact h
  have hp2 : ∀ (x : ℝ) (y : Point2), (point3ToR1R2.symm (x, y)) 2 = y 1 := by
    intro x y
    have h := congrArg (fun p : ℝ × Point2 => p.2 1) (point3ToR1R2.apply_symm_apply (x, y))
    rw [point3ToR1R2_apply] at h; exact h
  have hnorm_sq : ∀ (x : ℝ) (y : Point2),
      ‖point3ToR1R2.symm (x, y)‖ ^ 2 = x ^ 2 + ‖y‖ ^ 2 := by
    intro x y
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    rw [hp0 x y, hp1 x y, hp2 x y]; simp [Real.norm_eq_abs, sq_abs]; ring
  have hslice_mem : ∀ (x : ℝ) (y : Point2),
      y ∈ Prod.mk x ⁻¹' S ↔
        x ^ 2 + ‖y‖ ^ 2 ≤ R ^ 2 ∧ x < c * Real.sqrt (x ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    have hn : ‖point3ToR1R2.symm (x, y)‖ = Real.sqrt (x ^ 2 + ‖y‖ ^ 2) := by
      rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
    simp only [S, Set.mem_preimage, ballCap, Set.mem_ofPred_eq, hp0 x y, hn]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(Real.sqrt_le_iff.mp h1).2, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Real.sqrt_le_iff.mpr ⟨hR, h1⟩, h2⟩
  have hslice_vol : ∀ᵐ x ∂(volume : Measure ℝ),
      volume (Prod.mk x ⁻¹' S) =
        if x ∈ Set.Ioo (-R) 0 then ENNReal.ofReal (Real.pi * (R ^ 2 - x ^ 2))
        else if x ∈ Set.Ioo 0 (c * R) then ENNReal.ofReal (Real.pi * (R ^ 2 - x ^ 2 / c ^ 2))
        else 0 := by
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ -R ∧ x ≠ 0 ∧ x ≠ c * R := by
      have h1 : ({-R, 0, c * R} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact (Set.toFinite {-R, 0, c * R}).measure_zero volume
      filter_upwards [h1] with x hx
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      exact hx
    filter_upwards [hne] with x ⟨hne1, hne0, hne2⟩
    by_cases hneg : x ∈ Set.Ioo (-R) 0
    · simp only [hneg, ↓reduceIte]
      have hrad : 0 ≤ R ^ 2 - x ^ 2 := by nlinarith [hneg.1, hneg.2]
      have hset : Prod.mk x ⁻¹' S = Metric.closedBall (0 : Point2) (Real.sqrt (R ^ 2 - x ^ 2)) := by
        ext y; rw [hslice_mem, Metric.mem_closedBall, dist_zero_right]
        have hlt : x < c * Real.sqrt (x ^ 2 + ‖y‖ ^ 2) :=
          lt_of_lt_of_le hneg.2 (mul_nonneg hc0 (Real.sqrt_nonneg _))
        simp only [hlt, and_true]
        constructor
        · intro h; exact Real.le_sqrt_of_sq_le (by linarith)
        · intro h
          have := pow_le_pow_left₀ (norm_nonneg y) h 2
          rw [Real.sq_sqrt hrad] at this; linarith
      rw [hset, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt hrad, ← ENNReal.ofReal_mul hrad, mul_comm]
    · simp only [hneg, ↓reduceIte]
      by_cases hpos : x ∈ Set.Ioo 0 (c * R)
      · simp only [hpos, ↓reduceIte]
        have hc_pos : 0 < c := by
          by_contra hle; push Not at hle
          have hc_eq : c = 0 := le_antisymm hle hc0
          rw [hc_eq, zero_mul] at hpos; linarith [hpos.1, hpos.2]
        have hrad_out : 0 ≤ R ^ 2 - x ^ 2 := by
          have : x < R := lt_of_lt_of_le hpos.2 (by nlinarith)
          nlinarith [hpos.1]
        have hrad_in : 0 ≤ x ^ 2 * (1 - c ^ 2) / c ^ 2 := by
          have : 0 ≤ 1 - c ^ 2 := by nlinarith
          positivity
        have hin_le_out : Real.sqrt (x ^ 2 * (1 - c ^ 2) / c ^ 2) ≤ Real.sqrt (R ^ 2 - x ^ 2) := by
          apply Real.sqrt_le_sqrt
          have hx2 : x ^ 2 < c ^ 2 * R ^ 2 := by
            have := pow_lt_pow_left₀ hpos.2 (le_of_lt hpos.1) (by decide : 2 ≠ 0)
            simpa [mul_pow] using this
          rw [div_le_iff₀ (pow_pos hc_pos 2)]
          nlinarith
        have hset : Prod.mk x ⁻¹' S =
            Metric.closedBall (0 : Point2) (Real.sqrt (R ^ 2 - x ^ 2)) \
            Metric.closedBall (0 : Point2) (Real.sqrt (x ^ 2 * (1 - c ^ 2) / c ^ 2)) := by
          ext y
          simp only [hslice_mem, Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, not_le]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨Real.le_sqrt_of_sq_le (by linarith), ?_⟩
            rw [Real.sqrt_lt' (by
              by_contra h0; push Not at h0
              have hy0 : ‖y‖ = 0 := le_antisymm h0 (norm_nonneg y)
              rw [hy0, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq (le_of_lt hpos.1)] at h2
              nlinarith [hpos.1])]
            have hsq : x ^ 2 < (c * Real.sqrt (x ^ 2 + ‖y‖ ^ 2)) ^ 2 :=
              pow_lt_pow_left₀ h2 (le_of_lt hpos.1) (by decide)
            rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
            rw [div_lt_iff₀ (pow_pos hc_pos 2)]
            nlinarith
          · rintro ⟨h1, h2⟩
            have h1' : x ^ 2 + ‖y‖ ^ 2 ≤ R ^ 2 := by
              have := pow_le_pow_left₀ (norm_nonneg y) h1 2
              rw [Real.sq_sqrt hrad_out] at this; linarith
            refine ⟨h1', ?_⟩
            have h2' : x ^ 2 * (1 - c ^ 2) / c ^ 2 < ‖y‖ ^ 2 := by
              have := pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
              rwa [Real.sq_sqrt hrad_in] at this
            rw [div_lt_iff₀ (pow_pos hc_pos 2)] at h2'
            have hsq : x ^ 2 < (c * Real.sqrt (x ^ 2 + ‖y‖ ^ 2)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
            nlinarith [Real.sqrt_nonneg (x ^ 2 + ‖y‖ ^ 2), mul_nonneg hc0 (Real.sqrt_nonneg (x ^ 2 + ‖y‖ ^ 2)), hpos.1]
        rw [hset, measure_sdiff (Metric.closedBall_subset_closedBall hin_le_out)
              measurableSet_closedBall.nullMeasurableSet (by
                rw [EuclideanSpace.volume_closedBall_fin_two]
                exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top).ne)]
        rw [EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_closedBall_fin_two,
            ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
            Real.sq_sqrt hrad_out, Real.sq_sqrt hrad_in,
            ← ENNReal.ofReal_mul hrad_out, ← ENNReal.ofReal_mul hrad_in,
            ← ENNReal.ofReal_sub _ (mul_nonneg hrad_in (le_of_lt Real.pi_pos))]
        congr 1; field_simp [hc_pos.ne']; ring
      · simp only [hpos, ↓reduceIte]
        have hempty : Prod.mk x ⁻¹' S = ∅ := by
          ext y; simp only [Set.mem_empty_iff_false, iff_false]
          rw [hslice_mem]; rintro ⟨h1, h2⟩
          have hx_le_R : -R ≤ x ∧ x ≤ R := by
            have : x ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg ‖y‖]
            exact abs_le.mp (by rw [← sq_le_sq₀ (abs_nonneg x) hR, sq_abs]; exact this)
          by_cases hlt0 : x < 0
          · exact hneg ⟨lt_of_le_of_ne hx_le_R.1 (Ne.symm hne1), hlt0⟩
          · push Not at hlt0
            have hx_pos : 0 < x := lt_of_le_of_ne hlt0 (Ne.symm hne0)
            have hsqrt : Real.sqrt (x ^ 2 + ‖y‖ ^ 2) ≤ R := Real.sqrt_le_iff.mpr ⟨hR, h1⟩
            have hxc : x < c * R := lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left hsqrt hc0)
            exact hpos ⟨hx_pos, hxc⟩
        rw [hempty, measure_empty]
  rw [lintegral_congr_ae hslice_vol]
  have hsplit_fn : (fun x : ℝ =>
      if x ∈ Set.Ioo (-R) 0 then ENNReal.ofReal (Real.pi * (R ^ 2 - x ^ 2))
      else if x ∈ Set.Ioo 0 (c * R) then ENNReal.ofReal (Real.pi * (R ^ 2 - x ^ 2 / c ^ 2))
      else 0) =
      Set.indicator (Set.Ioo (-R) 0) (fun x => ENNReal.ofReal (Real.pi * (R ^ 2 - x ^ 2))) +
      Set.indicator (Set.Ioo 0 (c * R)) (fun x => ENNReal.ofReal (Real.pi * (R ^ 2 - x ^ 2 / c ^ 2))) := by
    ext x
    by_cases h1 : x ∈ Set.Ioo (-R) 0
    · have h2 : x ∉ Set.Ioo 0 (c * R) := fun h => by linarith [h1.2, h.1]
      simp [h1, h2]
    · by_cases h2 : x ∈ Set.Ioo 0 (c * R)
      · simp [h1, h2]
      · simp [h1, h2]
  rw [hsplit_fn]
  have hadd_lin : ∫⁻ x : ℝ, (Set.indicator (Set.Ioo (-R) 0) (fun x => ENNReal.ofReal (Real.pi * (R ^ 2 - x ^ 2))) +
      Set.indicator (Set.Ioo 0 (c * R)) (fun x => ENNReal.ofReal (Real.pi * (R ^ 2 - x ^ 2 / c ^ 2)))) x =
      (∫⁻ x : ℝ, Set.indicator (Set.Ioo (-R) 0) (fun x => ENNReal.ofReal (Real.pi * (R ^ 2 - x ^ 2))) x) +
      (∫⁻ x : ℝ, Set.indicator (Set.Ioo 0 (c * R)) (fun x => ENNReal.ofReal (Real.pi * (R ^ 2 - x ^ 2 / c ^ 2))) x) :=
    lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Ioo) _
  rw [hadd_lin, lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo]
  have hint1 : (∫⁻ x in Set.Ioo (-R) 0, ENNReal.ofReal (Real.pi * (R ^ 2 - x ^ 2))) =
      ENNReal.ofReal ((2 * Real.pi / 3) * R ^ 3) := by
    have hintOn1 : IntegrableOn (fun x : ℝ => Real.pi * (R ^ 2 - x ^ 2)) (Set.Ioo (-R) 0) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintOn1
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx => by
        have hpi := Real.pi_pos
        have hsq : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
        exact mul_nonneg hpi.le (sub_nonneg.mpr hsq)))]
    congr 1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    have hF : ∀ x ∈ Set.uIcc (-R) 0,
        HasDerivAt (fun t => Real.pi * (R ^ 2 * t - t ^ 3 / 3)) (Real.pi * (R ^ 2 - x ^ 2)) x := by
      intro x _
      have d1 : HasDerivAt (fun t => R ^ 2 * t) (R ^ 2) x := by simpa using (hasDerivAt_id x).const_mul (R ^ 2)
      have d2 : HasDerivAt (fun t => t ^ 3 / 3) (x ^ 2) x := by
        have := (hasDerivAt_pow 3 x).div_const 3; convert this using 1; ring
      exact (d1.sub d2).const_mul Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have hint2 : (∫⁻ x in Set.Ioo 0 (c * R), ENNReal.ofReal (Real.pi * (R ^ 2 - x ^ 2 / c ^ 2))) =
      ENNReal.ofReal ((2 * Real.pi / 3) * c * R ^ 3) := by
    by_cases hc_eq : c = 0
    · subst hc_eq; simp
    have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
    have hintOn2 : IntegrableOn (fun x : ℝ => Real.pi * (R ^ 2 - x ^ 2 / c ^ 2)) (Set.Ioo 0 (c * R)) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintOn2
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx => by
        have h1 : x ^ 2 ≤ c ^ 2 * R ^ 2 := by
          have := pow_le_pow_left₀ (le_of_lt hx.1) (le_of_lt hx.2) 2
          simpa [mul_pow] using this
        have h2 : x ^ 2 / c ^ 2 ≤ R ^ 2 := (div_le_iff₀ (pow_pos hc_pos 2)).mpr (by linarith)
        exact mul_nonneg (le_of_lt Real.pi_pos) (sub_nonneg.mpr h2)))]
    congr 1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity)]
    have hF : ∀ x ∈ Set.uIcc 0 (c * R),
        HasDerivAt (fun t => Real.pi * (R ^ 2 * t - t ^ 3 / (3 * c ^ 2)))
          (Real.pi * (R ^ 2 - x ^ 2 / c ^ 2)) x := by
      intro x _
      have d1 : HasDerivAt (fun t => R ^ 2 * t) (R ^ 2) x := by simpa using (hasDerivAt_id x).const_mul (R ^ 2)
      have d2 : HasDerivAt (fun t => t ^ 3 / (3 * c ^ 2)) (x ^ 2 / c ^ 2) x := by
        have := (hasDerivAt_pow 3 x).div_const (3 * c ^ 2)
        convert this using 1; field_simp [hc_pos.ne']; ring
      exact (d1.sub d2).const_mul Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp [hc_pos.ne']; ring
  rw [hint1, hint2, ← ENNReal.ofReal_add (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])]
  congr 1; ring

theorem volume_ballCap {R c : ℝ} (hR : 0 ≤ R) (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    volume (ballCap R c) = ENNReal.ofReal (((1 + c) / 2) * ((4 * Real.pi / 3) * R ^ 3)) := by
  by_cases hcm1 : c = -1
  · subst hcm1
    have hempty : ballCap R (-1) = ∅ := by
      ext z; simp only [ballCap, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      have hcoord : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
      linarith [(abs_le.mp hcoord).1]
    rw [hempty, measure_empty]; simp
  by_cases hc0 : 0 ≤ c
  · exact volume_ballCap_nonneg hR hc0 hc_hi
  · push Not at hc0
    have hc_gt : -1 < c := lt_of_le_of_ne hc_lo (Ne.symm hcm1)
    set a := -c
    have ha0 : 0 ≤ a := by linarith
    have ha1 : a ≤ 1 := by linarith
    have h1c : 0 < 1 - c ^ 2 := by nlinarith
    have hbdry_zero : volume {z : Point3 | ‖z‖ ≤ R ∧ z 0 = c * ‖z‖} = 0 := by
      let B0 : Set (ℝ × Point2) := point3ToR1R2.symm ⁻¹' {z : Point3 | ‖z‖ ≤ R ∧ z 0 = c * ‖z‖}
      have hB_meas : MeasurableSet {z : Point3 | ‖z‖ ≤ R ∧ z 0 = c * ‖z‖} :=
        (measurableSet_le continuous_norm.measurable measurable_const).inter
          (measurableSet_eq_fun (EuclideanSpace.proj 0).continuous.measurable
            (continuous_const.mul continuous_norm).measurable)
      have hB0_meas : MeasurableSet B0 := point3ToR1R2.symm.measurable hB_meas
      have hvol : volume {z : Point3 | ‖z‖ ≤ R ∧ z 0 = c * ‖z‖} = (volume.prod volume) B0 := by
        have h1 := point3ToR1R2_measurePreserving.measure_preimage_equiv B0
        have hpre : point3ToR1R2 ⁻¹' B0 = {z : Point3 | ‖z‖ ≤ R ∧ z 0 = c * ‖z‖} := by
          ext z; simp [B0]
        rwa [hpre] at h1
      rw [hvol, Measure.prod_apply_symm hB0_meas]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hB0_meas)).mpr ?_
      exact Filter.Eventually.of_forall fun y => by
        have hsub : (fun x => (x, y)) ⁻¹' B0 ⊆ {-Real.sqrt (c ^ 2 * ‖y‖ ^ 2 / (1 - c ^ 2))} := by
          intro x hx
          have hmem : point3ToR1R2.symm (x, y) ∈ {z : Point3 | ‖z‖ ≤ R ∧ z 0 = c * ‖z‖} := hx
          have h0 : (point3ToR1R2.symm (x, y)) 0 = x := by
            have h := congrArg Prod.fst (point3ToR1R2.apply_symm_apply (x, y))
            rw [point3ToR1R2_apply] at h; exact h
          have hnsq : ‖point3ToR1R2.symm (x, y)‖ ^ 2 = x ^ 2 + ‖y‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
            have hp1 : (point3ToR1R2.symm (x, y)) 1 = y 0 := by
              have h := congrArg (fun p : ℝ × Point2 => p.2 0) (point3ToR1R2.apply_symm_apply (x, y))
              rw [point3ToR1R2_apply] at h; exact h
            have hp2 : (point3ToR1R2.symm (x, y)) 2 = y 1 := by
              have h := congrArg (fun p : ℝ × Point2 => p.2 1) (point3ToR1R2.apply_symm_apply (x, y))
              rw [point3ToR1R2_apply] at h; exact h
            rw [h0, hp1, hp2]; simp [Real.norm_eq_abs, sq_abs]; ring
          have heq : x = c * ‖point3ToR1R2.symm (x, y)‖ := by rw [← h0]; exact hmem.2
          have hx_le0 : x ≤ 0 := by rw [heq]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hc0) (norm_nonneg _)
          have hsq : x ^ 2 = c ^ 2 * (x ^ 2 + ‖y‖ ^ 2) := by
            have h1 : x ^ 2 = (c * ‖point3ToR1R2.symm (x, y)‖) ^ 2 := congrArg (· ^ 2) heq
            calc x ^ 2 = (c * ‖point3ToR1R2.symm (x, y)‖) ^ 2 := h1
              _ = c ^ 2 * ‖point3ToR1R2.symm (x, y)‖ ^ 2 := by ring
              _ = c ^ 2 * (x ^ 2 + ‖y‖ ^ 2) := by rw [hnsq]
          have hsq2 : x ^ 2 = c ^ 2 * ‖y‖ ^ 2 / (1 - c ^ 2) := by
            rw [eq_div_iff h1c.ne']; linarith
          have hneg : -x = Real.sqrt (c ^ 2 * ‖y‖ ^ 2 / (1 - c ^ 2)) := by
            rw [← hsq2, ← neg_sq, Real.sqrt_sq (by linarith)]
          simp only [Set.mem_singleton_iff]; linarith
        exact measure_mono_null hsub (measure_singleton _)
    have hdisj : Disjoint (ballCap R c) (reflX '' ballCap R a) := by
      rw [Set.disjoint_left]
      rintro z hz ⟨w, hw, rfl⟩
      have h0 : (reflX w) 0 = -w 0 := rfl
      have hn : ‖reflX w‖ = ‖w‖ := reflX.norm_map w
      have h1 := hz.2; rw [h0, hn] at h1
      have h2 := hw.2; dsimp only [a] at h2
      linarith
    have hunion : Metric.closedBall (0 : Point3) R =
        (ballCap R c ∪ reflX '' ballCap R a) ∪ {z : Point3 | ‖z‖ ≤ R ∧ z 0 = c * ‖z‖} := by
      ext z; simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_union, ballCap,
        Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hz
        rcases lt_trichotomy (z 0) (c * ‖z‖) with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hz, hlt⟩)
        · exact Or.inr ⟨hz, heq⟩
        · left; right
          refine ⟨reflX z, ⟨by rwa [reflX.norm_map], ?_⟩, ?_⟩
          · have h0 : (reflX z) 0 = -z 0 := rfl
            rw [h0, reflX.norm_map]; dsimp only [a]; linarith
          · ext i; fin_cases i <;> simp [reflX, mkOrtho3]
      · rintro ((⟨hz, _⟩ | ⟨w, ⟨hw, _⟩, rfl⟩) | ⟨hz, _⟩)
        · exact hz
        · rwa [reflX.norm_map]
        · exact hz
    have hmeas_refl : MeasurableSet (reflX '' ballCap R a) :=
      reflX.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr (ballCap_measurableSet R a)
    have hvol_refl : volume (reflX '' ballCap R a) =
        ENNReal.ofReal (((1 + a) / 2) * ((4 * Real.pi / 3) * R ^ 3)) := by
      have himg : reflX '' ballCap R a = reflX.symm ⁻¹' ballCap R a := by
        ext z; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨w, hw, h⟩ => by rw [← h, reflX.symm_apply_apply]; exact hw,
          fun hz => ⟨reflX.symm z, hz, reflX.apply_symm_apply z⟩⟩
      have hmp : MeasurePreserving reflX.symm.toHomeomorph.toMeasurableEquiv volume volume :=
        reflX.symm.measurePreserving
      rw [himg]
      change volume (reflX.symm.toHomeomorph.toMeasurableEquiv ⁻¹' ballCap R a) = _
      rw [hmp.measure_preimage_equiv, volume_ballCap_nonneg hR ha0 ha1]
    have htot := volume_closedBall_point3 (0 : Point3) hR
    rw [hunion] at htot
    have hadd1 : volume ((ballCap R c ∪ reflX '' ballCap R a) ∪ {z : Point3 | ‖z‖ ≤ R ∧ z 0 = c * ‖z‖}) =
        volume (ballCap R c) + volume (reflX '' ballCap R a) := by
      have hsub_ae : ((ballCap R c ∪ reflX '' ballCap R a) ∪ {z : Point3 | ‖z‖ ≤ R ∧ z 0 = c * ‖z‖} : Set Point3) =ᵐ[volume]
          (ballCap R c ∪ reflX '' ballCap R a) :=
        MeasureTheory.union_ae_eq_left_of_ae_eq_empty (MeasureTheory.ae_eq_empty.mpr hbdry_zero)
      rw [measure_congr hsub_ae, measure_union hdisj hmeas_refl]
    rw [hadd1, hvol_refl] at htot
    have hsub_eq : volume (ballCap R c) =
        ENNReal.ofReal ((4 * Real.pi / 3) * R ^ 3) -
        ENNReal.ofReal (((1 + a) / 2) * ((4 * Real.pi / 3) * R ^ 3)) := by
      have hfin : ENNReal.ofReal (((1 + a) / 2) * ((4 * Real.pi / 3) * R ^ 3)) ≠ ⊤ :=
        ENNReal.ofReal_ne_top
      exact ENNReal.eq_sub_of_add_eq hfin htot
    rw [hsub_eq, ← ENNReal.ofReal_sub _ (by positivity [Real.pi_pos])]
    congr 1; dsimp only [a]; ring

noncomputable def shell3D (a b : ℝ) : Set Point3 :=
  Metric.closedBall (0 : Point3) b \ Metric.closedBall (0 : Point3) a

theorem volume_shell3D {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume (shell3D a b) = ENNReal.ofReal ((4 * Real.pi / 3) * (b ^ 3 - a ^ 3)) := by
  unfold shell3D
  rw [measure_sdiff (Metric.closedBall_subset_closedBall hab) measurableSet_closedBall.nullMeasurableSet
    (by rw [volume_closedBall_point3 _ ha]; exact ENNReal.ofReal_ne_top)]
  rw [volume_closedBall_point3 _ (le_trans ha hab), volume_closedBall_point3 _ ha,
      ← ENNReal.ofReal_sub _ (by positivity [Real.pi_pos])]
  congr 1; ring

theorem volume_shell_cap {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    volume (shell3D a b ∩ {z : Point3 | z 0 < c * ‖z‖}) =
      ENNReal.ofReal (((1 + c) / 2) * ((4 * Real.pi / 3) * (b ^ 3 - a ^ 3))) := by
  have hdiff : shell3D a b ∩ {z : Point3 | z 0 < c * ‖z‖} = ballCap b c \ ballCap a c := by
    ext z
    simp only [shell3D, ballCap, Set.mem_inter_iff, Set.mem_sdiff, Metric.mem_closedBall,
      dist_zero_right, Set.mem_ofPred_eq, not_and]
    constructor
    · rintro ⟨⟨hb, hna⟩, hlt⟩; exact ⟨⟨hb, hlt⟩, fun ha' _ => hna ha'⟩
    · rintro ⟨⟨hb, hlt⟩, hna⟩; exact ⟨⟨hb, fun ha' => hna ha' hlt⟩, hlt⟩
  have hsub : ballCap a c ⊆ ballCap b c := fun z hz => ⟨le_trans hz.1 hab, hz.2⟩
  have hnn_a : 0 ≤ ((1 + c) / 2) * ((4 * Real.pi / 3) * a ^ 3) := by
    have : 0 ≤ 1 + c := by linarith
    positivity [Real.pi_pos]
  rw [hdiff, measure_sdiff hsub (ballCap_measurableSet a c).nullMeasurableSet
    (by rw [volume_ballCap ha hc_lo hc_hi]; exact ENNReal.ofReal_ne_top)]
  rw [volume_ballCap (le_trans ha hab) hc_lo hc_hi, volume_ballCap ha hc_lo hc_hi,
      ← ENNReal.ofReal_sub _ hnn_a]
  congr 1; ring

theorem integral_shell_k3_weight_ge {r : ℝ} (hr : 0 < r) {i j : ℕ} (_hi : i < N3) (_hj : j < N3)
    {u v : Point3}
    (hv_lo : ((i : ℝ) / N3) * r < dist u v) (hv_hi : dist u v ≤ (((i + 1 : ℕ) : ℝ) / N3) * r) :
    k3FacReal i j * ((4 * Real.pi / 3) * ((((j + 1 : ℕ) : ℝ) / N3 * r) ^ 3 - ((j : ℝ) / N3 * r) ^ 3)) ≤
      ∫ w in (fun z => u + z) '' shell3D ((j : ℝ) / N3 * r) (((j + 1 : ℕ) : ℝ) / N3 * r),
        (if dist v w ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) := by
  set aj := (j : ℝ) / N3 * r
  set bj := ((j + 1 : ℕ) : ℝ) / N3 * r
  have haj_nn : 0 ≤ aj := by dsimp only [aj]; unfold N3; positivity
  have habj : aj ≤ bj := by
    dsimp only [aj, bj]; unfold N3
    have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    gcongr
  have hS_meas : MeasurableSet (shell3D aj bj) :=
    measurableSet_closedBall.diff measurableSet_closedBall
  have hshift : (∫ w in (fun z => u + z) '' shell3D aj bj,
      (if dist v w ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2)) =
      ∫ z in shell3D aj bj, (if dist (v - u) z ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) := by
    have heq_f : ∀ z : Point3, dist v (u + z) = dist (v - u) z := by
      intro z; rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    have h1 := (MeasureTheory.measurePreserving_add_left (volume : Measure Point3) u).setIntegral_image_emb
      (Homeomorph.addLeft u).measurableEmbedding
      (fun w : Point3 => if dist v w ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) (shell3D aj bj)
    simpa only [heq_f] using h1
  rw [hshift]
  have hvol_sh : (volume (shell3D aj bj)).toReal = (4 * Real.pi / 3) * (bj ^ 3 - aj ^ 3) := by
    rw [volume_shell3D haj_nn habj, ENNReal.toReal_ofReal (by
      have : aj ^ 3 ≤ bj ^ 3 := pow_le_pow_left₀ haj_nn habj 3
      positivity [Real.pi_pos, sub_nonneg.mpr this])]
  have hfin_sh : volume (shell3D aj bj) ≠ ⊤ := by
    rw [volume_shell3D haj_nn habj]; exact ENNReal.ofReal_ne_top
  have hmeas_d : MeasurableSet {z : Point3 | dist (v - u) z ≤ r} :=
    measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const
  have hint_f : IntegrableOn (fun z : Point3 => if dist (v - u) z ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2)
      (shell3D aj bj) volume := by
    refine Integrable.mono' (integrableOn_const hfin_sh (C := (1 : ℝ))) ?_ ?_
    · exact (Measurable.ite hmeas_d measurable_const measurable_const).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun z => by split_ifs <;> norm_num)
  by_cases h0 : i = 0 ∨ j = 0
  · unfold k3FacReal; simp only [h0, ↓reduceIte]
    have hconst : (1 : ℝ) / 6 * ((4 * Real.pi / 3) * (bj ^ 3 - aj ^ 3)) =
        ∫ _ in shell3D aj bj, ((1 : ℝ) / 6) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol_sh, mul_comm]
    rw [hconst]
    exact MeasureTheory.setIntegral_mono_on (integrableOn_const hfin_sh) hint_f hS_meas
      (fun z _ => by split_ifs <;> norm_num)
  · push Not at h0
    have hi_pos : 0 < i := Nat.pos_of_ne_zero h0.1
    have hj_pos : 0 < j := Nat.pos_of_ne_zero h0.2
    let c0 : ℝ :=
      if N3 * N3 ≤ i * i + j * j then
        min (((i * i + j * j - N3 * N3 : ℕ) : ℝ)) (2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) /
          (2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ))
      else
        -(min (((N3 * N3 - (i * i + j * j) : ℕ) : ℝ)) (2 * (i : ℝ) * (j : ℝ)) /
          (2 * (i : ℝ) * (j : ℝ)))
    have hc0_bounds : -1 ≤ c0 ∧ c0 ≤ 1 := by
      dsimp only [c0]; split_ifs
      · have hd : (0 : ℝ) < 2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by positivity
        exact ⟨by have : 0 ≤ min (((i * i + j * j - N3 * N3 : ℕ) : ℝ)) (2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) :=
                    le_min (Nat.cast_nonneg _) hd.le
                  linarith [div_nonneg this hd.le],
               (div_le_one hd).mpr (min_le_right _ _)⟩
      · have hd : (0 : ℝ) < 2 * (i : ℝ) * (j : ℝ) := by positivity
        have h1 : min (((N3 * N3 - (i * i + j * j) : ℕ) : ℝ)) (2 * (i : ℝ) * (j : ℝ)) / (2 * (i : ℝ) * (j : ℝ)) ≤ 1 :=
          (div_le_one hd).mpr (min_le_right _ _)
        have h0' : 0 ≤ min (((N3 * N3 - (i * i + j * j) : ℕ) : ℝ)) (2 * (i : ℝ) * (j : ℝ)) / (2 * (i : ℝ) * (j : ℝ)) :=
          div_nonneg (le_min (Nat.cast_nonneg _) hd.le) hd.le
        exact ⟨by linarith, by linarith⟩
    have hk3_eq : k3FacReal i j = 1 / 6 + (1 / 3) * ((1 + c0) / 2) := by
      unfold k3FacReal; dsimp only [c0]
      have hnot : ¬ (i = 0 ∨ j = 0) := by push Not; exact h0
      simp only [hnot, ↓reduceIte]
      split_ifs
      · have hd : (2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp [hd]; ring
      · have hd : (2 * (i : ℝ) * (j : ℝ)) ≠ 0 := by positivity
        field_simp [hd]; ring
    have hvu_pos : 0 < ‖v - u‖ := by
      have : 0 < dist u v := lt_of_le_of_lt (by unfold N3; positivity) hv_lo
      rwa [dist_comm, dist_eq_norm] at this
    set dir : Point3 := (1 / ‖v - u‖) • (v - u)
    have hdir : ‖dir‖ = 1 := by
      dsimp only [dir]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hvu_pos),
        one_div_mul_cancel hvu_pos.ne']
    obtain ⟨Φ, hΦ⟩ := exists_ortho_e0 dir hdir
    have hΦ_vu : Φ (WithLp.toLp 2 ![‖v - u‖, 0, 0]) = v - u := by
      have hv1 : (WithLp.toLp 2 ![‖v - u‖, 0, 0] : Point3) = ‖v - u‖ • WithLp.toLp 2 ![(1 : ℝ), 0, 0] := by
        ext k; fin_cases k <;> simp
      rw [hv1, map_smul, hΦ]; dsimp only [dir]; rw [smul_smul, mul_one_div_cancel hvu_pos.ne', one_smul]
    have hrot : (∫ z in shell3D aj bj, (if dist (v - u) z ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2)) =
        ∫ w in shell3D aj bj, (if dist (WithLp.toLp 2 ![‖v - u‖, 0, 0] : Point3) w ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) := by
      have hshell_img : Φ '' shell3D aj bj = shell3D aj bj := by
        ext z; simp only [Set.mem_image, shell3D, Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right]
        constructor
        · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩; rw [Φ.norm_map]; exact ⟨hw1, hw2⟩
        · intro hz; refine ⟨Φ.symm z, ?_, Φ.apply_symm_apply z⟩; rw [Φ.symm.norm_map]; exact hz
      have hdist_eq : ∀ w : Point3, dist (v - u) (Φ w) = dist (WithLp.toLp 2 ![‖v - u‖, 0, 0] : Point3) w := by
        intro w
        calc dist (v - u) (Φ w) = dist (Φ (WithLp.toLp 2 ![‖v - u‖, 0, 0])) (Φ w) := by rw [hΦ_vu]
          _ = dist (WithLp.toLp 2 ![‖v - u‖, 0, 0]) w := Φ.dist_map _ _
      have hmp := Φ.measurePreserving
      have h1 := MeasureTheory.MeasurePreserving.setIntegral_image_emb hmp Φ.toHomeomorph.measurableEmbedding
        (fun z : Point3 => if dist (v - u) z ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) (shell3D aj bj)
      rw [hshell_img] at h1
      rw [h1]
      refine MeasureTheory.setIntegral_congr_fun hS_meas fun w _ => ?_
      have hd : dist (v - u) (Φ w) = dist (WithLp.toLp 2 ![‖v - u‖, 0, 0] : Point3) w := hdist_eq w
      simp only [hd]
    rw [hrot]
    have hgt_r : ∀ w ∈ shell3D aj bj ∩ {w : Point3 | w 0 < c0 * ‖w‖},
        r < dist (WithLp.toLp 2 ![‖v - u‖, 0, 0] : Point3) w := by
      rintro w ⟨⟨hw_hi, hw_nlo⟩, hcap⟩
      have hw_lo : aj < ‖w‖ := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hw_nlo; exact hw_nlo
      have hw_le : ‖w‖ ≤ bj := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_hi
      have hρ1_lo : ((i : ℝ) / N3) * r < ‖v - u‖ := by rwa [dist_comm, dist_eq_norm] at hv_lo
      have hρ1_hi : ‖v - u‖ ≤ (((i + 1 : ℕ) : ℝ) / N3) * r := by rwa [dist_comm, dist_eq_norm] at hv_hi
      have hρ2_pos : 0 < ‖w‖ := lt_of_le_of_lt haj_nn hw_lo
      have hc0_le : c0 ≤ (‖v - u‖ ^ 2 + ‖w‖ ^ 2 - r ^ 2) / (2 * ‖v - u‖ * ‖w‖) := by
        have hN3pos : (0 : ℝ) < (N3 : ℝ) := by unfold N3; norm_num
        have hnum_gt : (((i : ℝ) ^ 2 + (j : ℝ) ^ 2 - (N3 : ℝ) ^ 2) / (N3 : ℝ) ^ 2) * r ^ 2 <
            ‖v - u‖ ^ 2 + ‖w‖ ^ 2 - r ^ 2 := by
          have h1 : (((i : ℝ) / N3) * r) ^ 2 < ‖v - u‖ ^ 2 :=
            pow_lt_pow_left₀ hρ1_lo (by positivity) (by decide)
          have h2 : aj ^ 2 < ‖w‖ ^ 2 :=
            pow_lt_pow_left₀ hw_lo haj_nn (by decide : 2 ≠ 0)
          have h3 : (((i : ℝ) / N3) * r) ^ 2 + aj ^ 2 - r ^ 2 =
              (((i : ℝ) ^ 2 + (j : ℝ) ^ 2 - (N3 : ℝ) ^ 2) / (N3 : ℝ) ^ 2) * r ^ 2 := by
            dsimp only [aj]; field_simp [hN3pos.ne']
          linarith
        dsimp only [c0]
        split_ifs with hge
        · have hsubR : (((i * i + j * j - N3 * N3 : ℕ) : ℝ)) = (i : ℝ) ^ 2 + (j : ℝ) ^ 2 - (N3 : ℝ) ^ 2 := by
            rw [Nat.cast_sub hge]; push_cast; ring
          have hden_le : 2 * ‖v - u‖ * ‖w‖ ≤ (2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / (N3 : ℝ) ^ 2) * r ^ 2 := by
            have hmul := mul_le_mul hρ1_hi hw_le hρ2_pos.le (by positivity)
            have heq : 2 * ((((i + 1 : ℕ) : ℝ) / N3 * r) * bj) =
                (2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / (N3 : ℝ) ^ 2) * r ^ 2 := by
              dsimp only [bj]; ring
            linarith
          have hnum_nn : 0 ≤ ((i * i + j * j - N3 * N3 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hmin_le : min (((i * i + j * j - N3 * N3 : ℕ) : ℝ)) (2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) ≤
              (i : ℝ) ^ 2 + (j : ℝ) ^ 2 - (N3 : ℝ) ^ 2 := by rw [← hsubR]; exact min_le_left _ _
          have h1 : min (((i * i + j * j - N3 * N3 : ℕ) : ℝ)) (2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) /
              (2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) ≤
              (((i : ℝ) ^ 2 + (j : ℝ) ^ 2 - (N3 : ℝ) ^ 2) / (N3 : ℝ) ^ 2 * r ^ 2) /
              ((2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / (N3 : ℝ) ^ 2) * r ^ 2) := by
            have hmul : (((i : ℝ) ^ 2 + (j : ℝ) ^ 2 - (N3 : ℝ) ^ 2) / (N3 : ℝ) ^ 2 * r ^ 2) /
                ((2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / (N3 : ℝ) ^ 2) * r ^ 2) =
                ((i : ℝ) ^ 2 + (j : ℝ) ^ 2 - (N3 : ℝ) ^ 2) / (2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
              field_simp [hN3pos.ne', hr.ne']
            rw [hmul]; exact div_le_div_of_nonneg_right hmin_le (by positivity)
          have h2 : (((i : ℝ) ^ 2 + (j : ℝ) ^ 2 - (N3 : ℝ) ^ 2) / (N3 : ℝ) ^ 2 * r ^ 2) /
              ((2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / (N3 : ℝ) ^ 2) * r ^ 2) ≤
              (‖v - u‖ ^ 2 + ‖w‖ ^ 2 - r ^ 2) / (2 * ‖v - u‖ * ‖w‖) := by
            have hnn1 : 0 ≤ ((i : ℝ) ^ 2 + (j : ℝ) ^ 2 - (N3 : ℝ) ^ 2) / (N3 : ℝ) ^ 2 * r ^ 2 := by
              rw [← hsubR]; positivity
            exact le_trans (div_le_div_of_nonneg_left hnn1 (by positivity) hden_le)
              (div_le_div_of_nonneg_right hnum_gt.le (by positivity))
          exact le_trans h1 h2
        · push Not at hge
          have hsubR : (((N3 * N3 - (i * i + j * j) : ℕ) : ℝ)) = (N3 : ℝ) ^ 2 - ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) := by
            rw [Nat.cast_sub (le_of_lt hge)]; push_cast; ring
          by_cases hneg : ‖v - u‖ ^ 2 + ‖w‖ ^ 2 - r ^ 2 ≥ 0
          · have hle0 : -(min (((N3 * N3 - (i * i + j * j) : ℕ) : ℝ)) (2 * (i : ℝ) * (j : ℝ)) /
                (2 * (i : ℝ) * (j : ℝ))) ≤ 0 := by
              have : 0 ≤ min (((N3 * N3 - (i * i + j * j) : ℕ) : ℝ)) (2 * (i : ℝ) * (j : ℝ)) /
                  (2 * (i : ℝ) * (j : ℝ)) := div_nonneg (le_min (Nat.cast_nonneg _) (by positivity)) (by positivity)
              linarith
            exact le_trans hle0 (div_nonneg hneg (by positivity))
          · push Not at hneg
            by_cases hcap1 : 2 * (i : ℝ) * (j : ℝ) ≤ ((N3 * N3 - (i * i + j * j) : ℕ) : ℝ)
            · have hm1 : -(min (((N3 * N3 - (i * i + j * j) : ℕ) : ℝ)) (2 * (i : ℝ) * (j : ℝ)) /
                  (2 * (i : ℝ) * (j : ℝ))) = -1 := by
                rw [min_eq_right hcap1, div_self (by positivity)]
              have hc0_eq : c0 = -1 := by
                dsimp only [c0]
                have hnot : ¬ (N3 * N3 ≤ i * i + j * j) := not_le.mpr hge
                simp only [hnot, ↓reduceIte]; exact hm1
              rw [hc0_eq] at hcap
              have hcoord : |w 0| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
              have hle_neg : -‖w‖ ≤ w 0 := (abs_le.mp hcoord).1
              have hcap' : w 0 < -1 * ‖w‖ := hcap
              have hcontra : False := by linarith
              exact hcontra.elim
            · push Not at hcap1
              have hden_ge : (2 * (i : ℝ) * (j : ℝ) / (N3 : ℝ) ^ 2) * r ^ 2 ≤ 2 * ‖v - u‖ * ‖w‖ := by
                have hmul := mul_le_mul hρ1_lo.le hw_lo.le haj_nn hvu_pos.le
                have heq : 2 * ((((i : ℝ) / N3) * r) * aj) =
                    (2 * (i : ℝ) * (j : ℝ) / (N3 : ℝ) ^ 2) * r ^ 2 := by
                  dsimp only [aj]; ring
                linarith
              have hm : min (((N3 * N3 - (i * i + j * j) : ℕ) : ℝ)) (2 * (i : ℝ) * (j : ℝ)) =
                  (N3 : ℝ) ^ 2 - ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) := by
                rw [min_eq_left hcap1.le, hsubR]
              rw [hm]
              have hpos_diff : 0 ≤ -(‖v - u‖ ^ 2 + ‖w‖ ^ 2 - r ^ 2) := by linarith
              have hle_diff : -(‖v - u‖ ^ 2 + ‖w‖ ^ 2 - r ^ 2) ≤
                  (((N3 : ℝ) ^ 2 - ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)) / (N3 : ℝ) ^ 2) * r ^ 2 := by
                have : -((((i : ℝ) ^ 2 + (j : ℝ) ^ 2 - (N3 : ℝ) ^ 2) / (N3 : ℝ) ^ 2) * r ^ 2) =
                    (((N3 : ℝ) ^ 2 - ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)) / (N3 : ℝ) ^ 2) * r ^ 2 := by ring
                linarith
              have hdiv_le : -(‖v - u‖ ^ 2 + ‖w‖ ^ 2 - r ^ 2) / (2 * ‖v - u‖ * ‖w‖) ≤
                  (((N3 : ℝ) ^ 2 - ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)) / (N3 : ℝ) ^ 2 * r ^ 2) /
                  ((2 * (i : ℝ) * (j : ℝ) / (N3 : ℝ) ^ 2) * r ^ 2) :=
                le_trans (div_le_div_of_nonneg_right hle_diff (by positivity))
                  (div_le_div_of_nonneg_left (by rw [← hsubR]; positivity) (by positivity) hden_ge)
              have hsimp : (((N3 : ℝ) ^ 2 - ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)) / (N3 : ℝ) ^ 2 * r ^ 2) /
                  ((2 * (i : ℝ) * (j : ℝ) / (N3 : ℝ) ^ 2) * r ^ 2) =
                  ((N3 : ℝ) ^ 2 - ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)) / (2 * (i : ℝ) * (j : ℝ)) := by
                field_simp [hN3pos.ne', hr.ne']
              rw [hsimp] at hdiv_le
              rw [neg_div] at hdiv_le; linarith
      have hdot : 2 * ‖v - u‖ * w 0 < ‖v - u‖ ^ 2 + ‖w‖ ^ 2 - r ^ 2 := by
        have h1 : w 0 < ((‖v - u‖ ^ 2 + ‖w‖ ^ 2 - r ^ 2) / (2 * ‖v - u‖ * ‖w‖)) * ‖w‖ :=
          lt_of_lt_of_le hcap (mul_le_mul_of_nonneg_right hc0_le hρ2_pos.le)
        have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * ‖v - u‖)
        have hrhs : 2 * ‖v - u‖ * (((‖v - u‖ ^ 2 + ‖w‖ ^ 2 - r ^ 2) / (2 * ‖v - u‖ * ‖w‖)) * ‖w‖) =
            ‖v - u‖ ^ 2 + ‖w‖ ^ 2 - r ^ 2 := by
          field_simp [hvu_pos.ne', hρ2_pos.ne']
        have h3 : 2 * ‖v - u‖ * w 0 < ‖v - u‖ ^ 2 + ‖w‖ ^ 2 - r ^ 2 := by
          simpa only [hrhs] using h2
        exact h3
      rw [← sq_lt_sq₀ hr.le dist_nonneg, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hw_sq : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
      have h0 : (![‖v - u‖, 0, 0] : Fin 3 → ℝ) 0 = ‖v - u‖ := rfl
      have h1 : (![‖v - u‖, 0, 0] : Fin 3 → ℝ) 1 = 0 := rfl
      have h2 : (![‖v - u‖, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [h0, h1, h2]
      nlinarith
    let Cset : Set Point3 := {w : Point3 | w 0 < c0 * ‖w‖}
    have hC_meas : MeasurableSet Cset :=
      measurableSet_lt (EuclideanSpace.proj 0).continuous.measurable
        (continuous_const.mul continuous_norm).measurable
    have hpw : ∀ w ∈ shell3D aj bj,
        (1 : ℝ) / 6 + Set.indicator Cset (fun _ => (1 : ℝ) / 3) w ≤
          if dist (WithLp.toLp 2 ![‖v - u‖, 0, 0] : Point3) w ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2 := by
      intro w hw
      by_cases hc : w ∈ Cset
      · have hlt := hgt_r w ⟨hw, hc⟩
        simp only [Set.indicator_of_mem hc, not_le.mpr hlt, ↓reduceIte]; norm_num
      · simp only [Set.indicator_of_notMem hc, add_zero]
        split_ifs <;> norm_num
    have hint_lb : IntegrableOn (fun w : Point3 => (1 : ℝ) / 6 + Set.indicator Cset (fun _ => (1 : ℝ) / 3) w)
        (shell3D aj bj) volume :=
      (integrableOn_const hfin_sh).add ((integrableOn_const hfin_sh).indicator hC_meas)
    have hint_r : IntegrableOn (fun w : Point3 =>
        if dist (WithLp.toLp 2 ![‖v - u‖, 0, 0] : Point3) w ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2)
        (shell3D aj bj) volume := by
      have hmd : MeasurableSet {w : Point3 | dist (WithLp.toLp 2 ![‖v - u‖, 0, 0] : Point3) w ≤ r} :=
        measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const
      refine Integrable.mono' (integrableOn_const hfin_sh (C := (1 : ℝ)))
        (Measurable.ite hmd measurable_const measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => by split_ifs <;> norm_num)
    have hmono := MeasureTheory.setIntegral_mono_on hint_lb hint_r hS_meas hpw
    have heval : (∫ w in shell3D aj bj, ((1 : ℝ) / 6 + Set.indicator Cset (fun _ => (1 : ℝ) / 3) w)) =
        k3FacReal i j * ((4 * Real.pi / 3) * (bj ^ 3 - aj ^ 3)) := by
      rw [MeasureTheory.integral_add (integrableOn_const hfin_sh) ((integrableOn_const hfin_sh).indicator hC_meas),
          MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol_sh,
          MeasureTheory.integral_indicator hC_meas, MeasureTheory.setIntegral_const, smul_eq_mul,
          Measure.real, Measure.restrict_apply hC_meas]
      have hcap_vol : (volume (Cset ∩ shell3D aj bj)).toReal =
          ((1 + c0) / 2) * ((4 * Real.pi / 3) * (bj ^ 3 - aj ^ 3)) := by
        rw [Set.inter_comm, volume_shell_cap haj_nn habj hc0_bounds.1 hc0_bounds.2,
            ENNReal.toReal_ofReal (by
              have h1 : 0 ≤ 1 + c0 := by linarith [hc0_bounds.1]
              have h2 : aj ^ 3 ≤ bj ^ 3 := pow_le_pow_left₀ haj_nn habj 3
              positivity [Real.pi_pos, sub_nonneg.mpr h2])]
      rw [hcap_vol, hk3_eq]; ring
    linarith

end Poisson109b
