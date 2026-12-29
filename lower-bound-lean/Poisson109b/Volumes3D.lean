module

public import Poisson109b.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace Poisson109b

open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology

abbrev Point2 := EuclideanSpace ℝ (Fin 2)

noncomputable def v2Coeff (t : ℝ) : ℝ :=
  Real.pi * (4 / 3 + t - t ^ 3 / 12)

noncomputable def point3ToR1R2 : Point3 ≃ᵐ ℝ × Point2 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans <|
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans <|
  (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma point3ToR1R2_apply (p : Point3) :
    point3ToR1R2 p = (p 0, WithLp.toLp 2 ![p 1, p 2]) := by
  ext
  · rfl
  · rename_i i; fin_cases i <;> rfl

lemma point3ToR1R2_measurePreserving : MeasurePreserving point3ToR1R2 volume (volume.prod volume) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume
      (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))
      (volume.prod (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  exact ((MeasurePreserving.id volume).prod h3).comp (h2.comp h1)

theorem volume_unitCube3 : volume unitCube3 = 1 := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hpre : unitCube3 = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [unitCube3, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [hpre, h1.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Icc]

theorem unitCube3_measurableSet : MeasurableSet unitCube3 := by
  have : unitCube3 = ⋂ i : Fin 3, (fun x : Point3 => x i) ⁻¹' Icc (0 : ℝ) 1 := by
    ext x; simp [unitCube3]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable

theorem volume_ball_point3 (x : Point3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal ((4 * Real.pi / 3) * r ^ 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  congr 1; ring

theorem volume_closedBall_point3 (x : Point3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal ((4 * Real.pi / 3) * r ^ 3) := by
  rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  congr 1; ring

theorem exists_ortho_e0 (u : Point3) (hu : ‖u‖ = 1) :
    ∃ Φ : Point3 ≃ₗᵢ[ℝ] Point3, Φ (WithLp.toLp 2 ![1, 0, 0]) = u := by
  have hsum : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1 := by
    have hnorm := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Fin.sum_univ_three] at hnorm
    simpa [Real.norm_eq_abs, sq_abs] using hnorm.symm
  let e1_vec : Point3 := WithLp.toLp 2 ![0, 1, 0]
  let e2_vec : Point3 := WithLp.toLp 2 ![0, 0, 1]
  have hex_frame : ∃ v w : Point3,
      (u 0) * (v 0) + (u 1) * (v 1) + (u 2) * (v 2) = 0 ∧
      (u 0) * (w 0) + (u 1) * (w 1) + (u 2) * (w 2) = 0 ∧
      (v 0) * (w 0) + (v 1) * (w 1) + (v 2) * (w 2) = 0 ∧
      (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 1 ∧
      (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1 := by
    by_cases h12 : (u 1) ^ 2 + (u 2) ^ 2 = 0
    · have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
      have hu2 : u 2 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
      refine ⟨e1_vec, e2_vec, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [e1_vec, e2_vec, hu1, hu2]
    · set s := Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h12))
      have hs2 : s ^ 2 = (u 1) ^ 2 + (u 2) ^ 2 := Real.sq_sqrt (by positivity)
      let v : Point3 := WithLp.toLp 2 ![0, -(u 2) / s, (u 1) / s]
      let w : Point3 := WithLp.toLp 2 ![-s, (u 0) * (u 1) / s, (u 0) * (u 2) / s]
      refine ⟨v, w, ?_, ?_, ?_, ?_, ?_⟩
      · simp [v]; field_simp [hs_pos.ne']; ring
      · simp [w]; field_simp [hs_pos.ne']; rw [hs2]; ring
      · simp [v, w]; field_simp [hs_pos.ne']; ring
      · simp [v]; field_simp [hs_pos.ne']; rw [add_comm]; exact hs2.symm
      · simp [w]; field_simp [hs_pos.ne']
        have h1 : s ^ 4 + u 0 ^ 2 * u 1 ^ 2 + u 0 ^ 2 * u 2 ^ 2 = s ^ 2 * (s ^ 2 + u 0 ^ 2) := by
          have : u 0 ^ 2 * u 1 ^ 2 + u 0 ^ 2 * u 2 ^ 2 = u 0 ^ 2 * (u 1 ^ 2 + u 2 ^ 2) := by ring
          rw [show s ^ 4 + u 0 ^ 2 * u 1 ^ 2 + u 0 ^ 2 * u 2 ^ 2 =
            s ^ 4 + (u 0 ^ 2 * u 1 ^ 2 + u 0 ^ 2 * u 2 ^ 2) by ring, this, ← hs2]; ring
        have h2 : s ^ 2 + u 0 ^ 2 = 1 := by linarith [hs2, hsum]
        rw [h1, h2]; ring
  obtain ⟨v, w, huv, huw, hvw, hvv, hww⟩ := hex_frame
  let f : Point3 →ₗ[ℝ] Point3 :=
    { toFun := fun x => (x 0) • u + (x 1) • v + (x 2) • w
      map_add' := fun x y => by ext i; simp [add_mul]; ring
      map_smul' := fun c x => by ext i; simp; ring }
  have hnorm_eq : ∀ x : Point3, ‖f x‖ = ‖x‖ := by
    intro x
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]
      have halg :
          (x 0 * u 0 + x 1 * v 0 + x 2 * w 0) ^ 2 +
          (x 0 * u 1 + x 1 * v 1 + x 2 * w 1) ^ 2 +
          (x 0 * u 2 + x 1 * v 2 + x 2 * w 2) ^ 2 =
          (x 0) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) +
          (x 1) ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
          (x 2) ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) +
          2 * x 0 * x 1 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) +
          2 * x 0 * x 2 * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) +
          2 * x 1 * x 2 * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) := by ring
      rw [halg, hsum, hvv, hww, huv, huw, hvw]; ring
    have h1 : 0 ≤ ‖f x‖ := norm_nonneg _
    have h2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith
  let li : Point3 →ₗᵢ[ℝ] Point3 := ⟨f, hnorm_eq⟩
  have hsurj : Function.Surjective li := by
    have hinj := li.injective
    exact LinearMap.injective_iff_surjective.mp hinj
  refine ⟨LinearIsometryEquiv.ofSurjective li hsurj, ?_⟩
  ext i
  simp [li, f]

lemma volume_inter_balls_aligned {r d : ℝ} (hr : 0 ≤ r) (hd0 : 0 ≤ d) (hd2 : d ≤ 2 * r) :
    volume (Metric.ball (WithLp.toLp 2 ![-(d / 2), 0, 0] : Point3) r ∩
            Metric.ball (WithLp.toLp 2 ![d / 2, 0, 0] : Point3) r) =
      ENNReal.ofReal (Real.pi * (4 / 3 * r ^ 3 - d * r ^ 2 + d ^ 3 / 12)) := by
  let a : Point3 := WithLp.toLp 2 ![-(d / 2), 0, 0]
  let b : Point3 := WithLp.toLp 2 ![d / 2, 0, 0]
  let S : Set (ℝ × Point2) := point3ToR1R2 '' (Metric.ball a r ∩ Metric.ball b r)
  have hS_meas : MeasurableSet S := by
    have hpre : S = point3ToR1R2.symm ⁻¹' (Metric.ball a r ∩ Metric.ball b r) := by
      ext p; simp only [Set.mem_preimage, Set.mem_image, S]
      constructor
      · rintro ⟨q, hq, rfl⟩; simpa using hq
      · intro hp; exact ⟨point3ToR1R2.symm p, hp, point3ToR1R2.apply_symm_apply p⟩
    rw [hpre]
    exact (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet.preimage point3ToR1R2.symm.measurable
  have hvol_eq : volume (Metric.ball a r ∩ Metric.ball b r) = (volume.prod volume) S := by
    have hpre : Metric.ball a r ∩ Metric.ball b r = point3ToR1R2 ⁻¹' S := by
      ext p; simp [S]
    rw [hpre, point3ToR1R2_measurePreserving.measure_preimage hS_meas.nullMeasurableSet]
  rw [hvol_eq, Measure.prod_apply hS_meas]
  have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' S) =
      if |t| < r - d / 2 then ENNReal.ofReal (Real.pi * (r ^ 2 - (|t| + d / 2) ^ 2)) else 0 := by
    intro t
    have hmem : ∀ y : Point2, y ∈ Prod.mk t ⁻¹' S ↔
        (t + d / 2) ^ 2 + ‖y‖ ^ 2 < r ^ 2 ∧ (t - d / 2) ^ 2 + ‖y‖ ^ 2 < r ^ 2 := by
      intro y
      simp only [Set.mem_preimage, S, Set.mem_image, Set.mem_inter_iff, Metric.mem_ball]
      constructor
      · rintro ⟨p, ⟨hpa, hpb⟩, hp⟩
        have hpt : p 0 = t := congrArg Prod.fst hp
        have hpy : WithLp.toLp 2 ![p 1, p 2] = y := by
          have := congrArg Prod.snd hp; rwa [point3ToR1R2_apply] at this
        have hy2 : ‖y‖ ^ 2 = (p 1) ^ 2 + (p 2) ^ 2 := by
          rw [← hpy, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have hda : dist p a ^ 2 < r ^ 2 := by nlinarith [dist_nonneg (x := p) (y := a), hpa]
        have hdb : dist p b ^ 2 < r ^ 2 := by nlinarith [dist_nonneg (x := p) (y := b), hpb]
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three] at hda hdb
        simp [a, b, Real.dist_eq, sq_abs, hpt] at hda hdb
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        have hr_pos : 0 < r := by nlinarith [sq_nonneg (t + d / 2), sq_nonneg ‖y‖, hr]
        let p : Point3 := WithLp.toLp 2 ![t, y 0, y 1]
        refine ⟨p, ⟨?_, ?_⟩, ?_⟩
        · rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hr_pos, Fin.sum_univ_three]
          have hy2 : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          simp [p, a, Real.dist_eq, sq_abs]
          linarith
        · rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hr_pos, Fin.sum_univ_three]
          have hy2 : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          simp [p, b, Real.dist_eq, sq_abs]
          linarith
        · rw [point3ToR1R2_apply]; ext; rfl; rename_i i; fin_cases i <;> rfl
    have hmax : max ((t + d / 2) ^ 2) ((t - d / 2) ^ 2) = (|t| + d / 2) ^ 2 := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht, max_eq_left (by nlinarith)]
      · rw [abs_of_nonpos ht, max_eq_right (by nlinarith)]; ring
    by_cases hlt : |t| < r - d / 2
    · simp only [hlt, ↓reduceIte]
      have hrad_pos : 0 < r ^ 2 - (|t| + d / 2) ^ 2 := by
        have h1 : |t| + d / 2 < r := by linarith
        have h2 : 0 ≤ |t| + d / 2 := by linarith [abs_nonneg t]
        nlinarith
      have hball : Prod.mk t ⁻¹' S = Metric.ball (0 : Point2) (Real.sqrt (r ^ 2 - (|t| + d / 2) ^ 2)) := by
        ext y
        rw [hmem y, Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg y) (Real.sqrt_nonneg _),
          Real.sq_sqrt hrad_pos.le]
        constructor
        · rintro ⟨h1, h2⟩
          have hltm : max ((t + d / 2) ^ 2) ((t - d / 2) ^ 2) < r ^ 2 - ‖y‖ ^ 2 :=
            max_lt (by linarith) (by linarith)
          rw [hmax] at hltm; linarith
        · intro h
          have h1 : (t + d / 2) ^ 2 ≤ (|t| + d / 2) ^ 2 := by rw [← hmax]; exact le_max_left _ _
          have h2 : (t - d / 2) ^ 2 ≤ (|t| + d / 2) ^ 2 := by rw [← hmax]; exact le_max_right _ _
          exact ⟨by linarith, by linarith⟩
      rw [hball, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt hrad_pos.le, ← ENNReal.ofReal_mul hrad_pos.le]
      congr 1; ring
    · simp only [hlt, ↓reduceIte]
      have hemp : Prod.mk t ⁻¹' S = ∅ := by
        ext y; simp only [Set.mem_empty_iff_false, iff_false]
        rw [hmem y]
        intro ⟨h1, h2⟩
        have hge : r ≤ |t| + d / 2 := by linarith
        have hbig : r ^ 2 ≤ (|t| + d / 2) ^ 2 := pow_le_pow_left₀ hr hge 2
        have hltm : max ((t + d / 2) ^ 2) ((t - d / 2) ^ 2) < r ^ 2 - ‖y‖ ^ 2 :=
          max_lt (by linarith) (by linarith)
        rw [hmax] at hltm
        nlinarith [sq_nonneg ‖y‖]
      rw [hemp, measure_empty]
  simp_rw [hslice]
  set L := r - d / 2
  have hL : 0 ≤ L := by dsimp only [L]; linarith
  have hlhs_eq : ∫⁻ t : ℝ, (if |t| < L then ENNReal.ofReal (Real.pi * (r ^ 2 - (|t| + d / 2) ^ 2)) else 0) =
      ENNReal.ofReal (∫ t in (-L)..L, Real.pi * (r ^ 2 - (|t| + d / 2) ^ 2)) := by
    have hnn : ∀ t ∈ Set.Ioo (-L) L, 0 ≤ Real.pi * (r ^ 2 - (|t| + d / 2) ^ 2) := by
      intro t ht
      have habs : |t| < L := abs_lt.mpr ht
      have h1 : |t| + d / 2 < r := by dsimp only [L] at habs; linarith
      have h2 : 0 ≤ |t| + d / 2 := by linarith [abs_nonneg t]
      exact mul_nonneg Real.pi_pos.le (by nlinarith)
    have hset : (fun t : ℝ => if |t| < L then ENNReal.ofReal (Real.pi * (r ^ 2 - (|t| + d / 2) ^ 2)) else 0) =
        Set.indicator (Set.Ioo (-L) L) (fun t => ENNReal.ofReal (Real.pi * (r ^ 2 - (|t| + d / 2) ^ 2))) := by
      ext t; simp [Set.indicator, abs_lt]
    rw [hset, MeasureTheory.lintegral_indicator measurableSet_Ioo]
    have hcont : Continuous (fun t : ℝ => Real.pi * (r ^ 2 - (|t| + d / 2) ^ 2)) := by fun_prop
    have hint : IntegrableOn (fun t : ℝ => Real.pi * (r ^ 2 - (|t| + d / 2) ^ 2)) (Set.Ioo (-L) L) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hnn t ht)]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hlhs_eq]
  congr 1
  have hcont : Continuous (fun t : ℝ => Real.pi * (r ^ 2 - (|t| + d / 2) ^ 2)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hneg : (∫ t in (-L)..0, Real.pi * (r ^ 2 - (|t| + d / 2) ^ 2)) =
      ∫ t in (0 : ℝ)..L, Real.pi * (r ^ 2 - (t + d / 2) ^ 2) := by
    have hcn := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ => Real.pi * (r ^ 2 - (|t| + d / 2) ^ 2)) (a := (0 : ℝ)) (b := L)
    simp only [neg_zero, abs_neg] at hcn
    rw [← hcn]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hL] at ht
    rw [abs_of_nonneg ht.1]
  have hpos : (∫ t in (0 : ℝ)..L, Real.pi * (r ^ 2 - (|t| + d / 2) ^ 2)) =
      ∫ t in (0 : ℝ)..L, Real.pi * (r ^ 2 - (t + d / 2) ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hL] at ht
    rw [abs_of_nonneg ht.1]
  rw [hneg, hpos]
  let F : ℝ → ℝ := fun t => Real.pi * (r ^ 2 * t - (t + d / 2) ^ 3 / 3)
  have hderiv : ∀ t ∈ Set.uIcc 0 L, HasDerivAt F (Real.pi * (r ^ 2 - (t + d / 2) ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => r ^ 2 * x) (r ^ 2 * 1) t := (hasDerivAt_id t).const_mul (r ^ 2)
    have h2 : HasDerivAt (fun x : ℝ => (x + d / 2) ^ 3 / 3) (3 * (t + d / 2) ^ 2 * 1 / 3) t := by
      exact (((hasDerivAt_id t).add_const (d / 2)).pow 3).div_const 3
    exact ((h1.sub h2).const_mul Real.pi).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp only [F, L]
  ring

theorem volume_inter_balls_point3 (x y : Point3) {r : ℝ} (hr : 0 ≤ r) (hd : dist x y ≤ 2 * r) :
    volume (Metric.ball x r ∩ Metric.ball y r) =
      ENNReal.ofReal (Real.pi * (4 / 3 * r ^ 3 - dist x y * r ^ 2 + (dist x y) ^ 3 / 12)) := by
  by_cases hxy : x = y
  · subst hxy
    rw [Set.inter_self, dist_self, volume_ball_point3 x hr]
    congr 1; ring
  · set d := dist x y
    have hd_pos : 0 < d := dist_pos.mpr hxy
    let u : Point3 := d⁻¹ • (y - x)
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), ← dist_eq_norm']
      exact inv_mul_cancel₀ hd_pos.ne'
    obtain ⟨Φ, hΦ⟩ := exists_ortho_e0 u hu
    let mid : Point3 := ((1 : ℝ) / 2) • (x + y)
    let a : Point3 := WithLp.toLp 2 ![-(d / 2), 0, 0]
    let b : Point3 := WithLp.toLp 2 ![d / 2, 0, 0]
    have ha_map : Φ a + mid = x := by
      have ha_eq : a = -(d / 2) • (WithLp.toLp 2 ![1, 0, 0] : Point3) := by
        ext i; fin_cases i <;> simp [a]
      rw [ha_eq, map_smul, hΦ]
      ext i; simp only [u, mid, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hd_pos.ne']; ring
    have hb_map : Φ b + mid = y := by
      have hb_eq : b = (d / 2) • (WithLp.toLp 2 ![1, 0, 0] : Point3) := by
        ext i; fin_cases i <;> simp [b]
      rw [hb_eq, map_smul, hΦ]
      ext i; simp only [u, mid, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hd_pos.ne']; ring
    let T : Point3 → Point3 := fun z => Φ z + mid
    have hT_mp : MeasurePreserving T volume volume :=
      (measurePreserving_add_right volume mid).comp Φ.measurePreserving
    have hpre : T ⁻¹' (Metric.ball x r ∩ Metric.ball y r) = Metric.ball a r ∩ Metric.ball b r := by
      ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, T, ← ha_map, ← hb_map,
        dist_add_right, Φ.isometry.dist_eq]
    rw [← hT_mp.measure_preimage (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet.nullMeasurableSet,
      hpre]
    exact volume_inter_balls_aligned hr hd_pos.le hd

theorem volume_lune_point3 (x y : Point3) :
    volume (Metric.ball x (dist x y) ∩ Metric.ball y (dist x y)) =
      ENNReal.ofReal ((5 * Real.pi / 12) * (dist x y) ^ 3) := by
  have hd : dist x y ≤ 2 * dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  rw [volume_inter_balls_point3 x y dist_nonneg hd]
  congr 1; ring

theorem volume_union_two_closedBalls (x y : Point3) {r : ℝ} (hr : 0 < r) (hd : dist x y ≤ 2 * r) :
    volume (Metric.closedBall x r ∪ Metric.closedBall y r) =
      ENNReal.ofReal (v2Coeff (dist x y / r) * r ^ 3) := by
  have hdiff_zero : ∀ c : Point3, volume (Metric.closedBall c r \ Metric.ball c r) = 0 := by
    intro c
    have hsub : Metric.ball c r ⊆ Metric.closedBall c r := Metric.ball_subset_closedBall
    have hfin : volume (Metric.ball c r) ≠ ⊤ := by rw [volume_ball_point3 c hr.le]; exact ENNReal.ofReal_ne_top
    rw [measure_sdiff hsub Metric.isOpen_ball.nullMeasurableSet hfin,
      volume_closedBall_point3 c hr.le, volume_ball_point3 c hr.le, tsub_self]
  have hinter_eq : volume (Metric.closedBall x r ∩ Metric.closedBall y r) =
      volume (Metric.ball x r ∩ Metric.ball y r) := by
    apply le_antisymm
    · have hsub : Metric.closedBall x r ∩ Metric.closedBall y r ⊆
          (Metric.ball x r ∩ Metric.ball y r) ∪
          ((Metric.closedBall x r \ Metric.ball x r) ∪ (Metric.closedBall y r \ Metric.ball y r)) := by
        intro z ⟨hzx, hzy⟩
        by_cases h1 : z ∈ Metric.ball x r
        · by_cases h2 : z ∈ Metric.ball y r
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨hzy, h2⟩)
        · exact Or.inr (Or.inl ⟨hzx, h1⟩)
      calc volume (Metric.closedBall x r ∩ Metric.closedBall y r)
          ≤ volume (Metric.ball x r ∩ Metric.ball y r) +
            (volume (Metric.closedBall x r \ Metric.ball x r) + volume (Metric.closedBall y r \ Metric.ball y r)) :=
              le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) (add_le_add le_rfl (measure_union_le _ _)))
        _ = volume (Metric.ball x r ∩ Metric.ball y r) := by rw [hdiff_zero x, hdiff_zero y, add_zero, add_zero]
    · exact measure_mono (Set.inter_subset_inter Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hinc := measure_union_add_inter (μ := (volume : Measure Point3)) (Metric.closedBall x r)
    (t := Metric.closedBall y r) Metric.isClosed_closedBall.measurableSet
  rw [hinter_eq, volume_closedBall_point3 x hr.le, volume_closedBall_point3 y hr.le,
    volume_inter_balls_point3 x y hr.le hd] at hinc
  have hfin : volume (Metric.ball x r ∩ Metric.ball y r) ≠ ⊤ := by
    rw [volume_inter_balls_point3 x y hr.le hd]; exact ENNReal.ofReal_ne_top
  have hunion_eq : volume (Metric.closedBall x r ∪ Metric.closedBall y r) =
      ENNReal.ofReal ((4 * Real.pi / 3) * r ^ 3 + (4 * Real.pi / 3) * r ^ 3 -
        Real.pi * (4 / 3 * r ^ 3 - dist x y * r ^ 2 + (dist x y) ^ 3 / 12)) := by
    have hnn1 : 0 ≤ (4 * Real.pi / 3) * r ^ 3 := by positivity
    have hnn2 : 0 ≤ Real.pi * (4 / 3 * r ^ 3 - dist x y * r ^ 2 + (dist x y) ^ 3 / 12) := by
      have hfactor : 4 / 3 * r ^ 3 - dist x y * r ^ 2 + (dist x y) ^ 3 / 12 =
          (2 * r - dist x y) ^ 2 * (4 * r + dist x y) / 12 := by ring
      rw [hfactor]
      have hd0 : 0 ≤ dist x y := dist_nonneg
      exact mul_nonneg Real.pi_pos.le (by positivity)
    rw [← ENNReal.ofReal_add hnn1 hnn1] at hinc
    have hsub := congrArg (· - ENNReal.ofReal (Real.pi * (4 / 3 * r ^ 3 - dist x y * r ^ 2 + (dist x y) ^ 3 / 12))) hinc
    simp only [ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top] at hsub
    rw [hsub, ← ENNReal.ofReal_sub _ hnn2]
  rw [hunion_eq]
  congr 1
  unfold v2Coeff
  field_simp [hr.ne']
  ring

theorem volume_union_three_closedBalls_le (x y z : Point3) {r : ℝ} (hr : 0 < r)
    (hxy : dist x y ≤ 2 * r) (hxz : dist x z ≤ 2 * r) :
    volume (Metric.closedBall x r ∪ Metric.closedBall y r ∪ Metric.closedBall z r) ≤
      ENNReal.ofReal ((v2Coeff (dist x y / r) + v2Coeff (dist x z / r) - 4 * Real.pi / 3) * r ^ 3) := by
  let A := Metric.closedBall x r
  let B := Metric.closedBall y r
  let C := Metric.closedBall z r
  have hdisj : A ∪ B ∪ C = (A ∪ B) ∪ (C \ (A ∪ B)) := (Set.union_sdiff_self).symm
  have hmono : C \ (A ∪ B) ⊆ C \ A := Set.sdiff_subset_sdiff_right Set.subset_union_left
  have hAC : volume (A ∪ C) = volume A + volume (C \ A) := by
    have h1 : A ∪ C = A ∪ (C \ A) := Set.union_sdiff_self.symm
    rw [h1, measure_union disjoint_sdiff_self_right (Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet)]
  have hle : volume (A ∪ B ∪ C) ≤ volume (A ∪ B) + volume (C \ A) := by
    rw [hdisj]
    exact le_trans (measure_union_le _ _) (add_le_add le_rfl (measure_mono hmono))
  have hfinA : volume A ≠ ⊤ := by rw [volume_closedBall_point3 x hr.le]; exact ENNReal.ofReal_ne_top
  have hCA : volume (C \ A) = volume (A ∪ C) - volume A := by
    rw [hAC, ENNReal.add_sub_cancel_left hfinA]
  rw [hCA, volume_union_two_closedBalls x y hr hxy, volume_union_two_closedBalls x z hr hxz,
    volume_closedBall_point3 x hr.le] at hle
  have hnnA : 0 ≤ (4 * Real.pi / 3) * r ^ 3 := by positivity
  have hv2_nn : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → 0 ≤ v2Coeff t * r ^ 3 := fun t ht0 ht2 => by
    unfold v2Coeff
    have ht2sq : t ^ 2 ≤ 4 := by nlinarith
    have hpoly : 0 ≤ 4 / 3 + t - t ^ 3 / 12 := by nlinarith
    exact mul_nonneg (mul_nonneg Real.pi_pos.le hpoly) (by positivity)
  have hnn_diff : 0 ≤ v2Coeff (dist x z / r) * r ^ 3 - (4 * Real.pi / 3) * r ^ 3 := by
    have h1 : (4 * Real.pi / 3) * r ^ 3 ≤ v2Coeff (dist x z / r) * r ^ 3 := by
      have hm : volume A ≤ volume (A ∪ C) := measure_mono Set.subset_union_left
      rw [volume_closedBall_point3 x hr.le, volume_union_two_closedBalls x z hr hxz] at hm
      exact (ENNReal.ofReal_le_ofReal_iff (hv2_nn _ (div_nonneg dist_nonneg hr.le) ((div_le_iff₀ hr).mpr hxz))).mp hm
    linarith
  rw [← ENNReal.ofReal_sub _ hnnA, ← ENNReal.ofReal_add (hv2_nn _ (div_nonneg dist_nonneg hr.le) ((div_le_iff₀ hr).mpr hxy)) hnn_diff] at hle
  have harg : v2Coeff (dist x y / r) * r ^ 3 + (v2Coeff (dist x z / r) * r ^ 3 - 4 * Real.pi / 3 * r ^ 3) =
      (v2Coeff (dist x y / r) + v2Coeff (dist x z / r) - 4 * Real.pi / 3) * r ^ 3 := by ring
  rwa [harg] at hle

theorem tendsto_one_sub_div_pow_exp {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    Tendsto (fun n : ℕ => (1 - c / (n : ℝ)) ^ (n - k)) atTop (nhds (Real.exp (-c))) := by
  have hlim_ratio1 : Tendsto (fun n : ℕ => -c * (((n - k : ℕ) : ℝ) / (n : ℝ))) atTop (nhds (-c)) := by
    have hr : Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - (k : ℝ) / (n : ℝ)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (max k 1)] with n hn
      have hnk : k ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hnk]; field_simp [hnpos]
    simpa using tendsto_const_nhds.mul hr
  have hlim_ratio2 : Tendsto (fun n : ℕ => -c * (((n - k : ℕ) : ℝ) / ((n : ℝ) - c))) atTop (nhds (-c)) := by
    have hr : Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) / ((n : ℝ) - c)) atTop (nhds 1) := by
      have hnum : Tendsto (fun n : ℕ => (1 : ℝ) - (k : ℝ) / (n : ℝ)) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (k : ℝ)))
      have hden : Tendsto (fun n : ℕ => (1 : ℝ) - c / (n : ℝ)) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := c))
      have hdiv : Tendsto (fun n : ℕ => ((1 : ℝ) - (k : ℝ) / (n : ℝ)) / ((1 : ℝ) - c / (n : ℝ))) atTop (nhds (1 / 1)) :=
        hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (max k (Nat.ceil c + 1))] with n hn
      have hnk : k ≤ n := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn)
      have hceil_lt : Nat.ceil c < n := by have := lt_of_le_of_lt (le_max_right _ _) hn; omega
      have hnc : c < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil c) (by exact_mod_cast hceil_lt)
      have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      rw [Nat.cast_sub hnk]
      have hsub_ne : (n : ℝ) - c ≠ 0 := by linarith
      field_simp [hnpos.ne', hsub_ne]
    simpa using tendsto_const_nhds.mul hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (Real.continuous_exp.continuousAt.tendsto.comp hlim_ratio2)
    (Real.continuous_exp.continuousAt.tendsto.comp hlim_ratio1) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (Nat.ceil c + 1)] with n hn
    have hceil_lt : Nat.ceil c < n := by omega
    have hnc : c < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil c) (by exact_mod_cast hceil_lt)
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have h1sub_pos : 0 < 1 - c / (n : ℝ) := by rw [sub_pos, div_lt_one hnpos]; exact hnc
    have hstep : Real.exp (-c / ((n : ℝ) - c)) ≤ 1 - c / (n : ℝ) := by
      have hinv : (1 - c / (n : ℝ))⁻¹ = 1 + c / ((n : ℝ) - c) := by
        have hsub : (n : ℝ) - c ≠ 0 := by linarith
        field_simp [hnpos.ne', hsub]; ring
      have hexp : 1 + c / ((n : ℝ) - c) ≤ Real.exp (c / ((n : ℝ) - c)) := by
        linarith [Real.add_one_le_exp (c / ((n : ℝ) - c))]
      rw [← hinv] at hexp
      have := inv_anti₀ (inv_pos.mpr h1sub_pos) hexp
      rw [inv_inv, ← Real.exp_neg, ← neg_div] at this
      exact this
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hstep (n - k)
    rw [← Real.exp_nat_mul] at hpow
    have harg : ((n - k : ℕ) : ℝ) * (-c / ((n : ℝ) - c)) = -c * (((n - k : ℕ) : ℝ) / ((n : ℝ) - c)) := by ring
    simpa only [Function.comp_apply, harg] using hpow
  · filter_upwards [Filter.eventually_gt_atTop (Nat.ceil c + 1)] with n hn
    have hceil_lt : Nat.ceil c < n := by omega
    have hnc : c < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil c) (by exact_mod_cast hceil_lt)
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have h1sub_nn : 0 ≤ 1 - c / (n : ℝ) := by rw [sub_nonneg, div_le_one hnpos]; exact hnc.le
    have hstep : 1 - c / (n : ℝ) ≤ Real.exp (-c / (n : ℝ)) := by
      have h1 := Real.add_one_le_exp (-c / (n : ℝ))
      have h2 : -c / (n : ℝ) + 1 = 1 - c / (n : ℝ) := by ring
      linarith
    have hpow := pow_le_pow_left₀ h1sub_nn hstep (n - k)
    rw [← Real.exp_nat_mul] at hpow
    have harg : ((n - k : ℕ) : ℝ) * (-c / (n : ℝ)) = -c * (((n - k : ℕ) : ℝ) / (n : ℝ)) := by ring
    simpa only [Function.comp_apply, harg] using hpow

end Poisson109b
