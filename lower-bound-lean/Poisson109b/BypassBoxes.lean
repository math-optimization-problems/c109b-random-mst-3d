module

public import Poisson109b.CertCore
public import Poisson109b.CertSound
public import Poisson109b.Volumes3D
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace Poisson109b

open MeasureTheory Set Finset
open scoped Classical ENNReal Pointwise

noncomputable def openLune (u v : Point3) : Set Point3 :=
  Metric.ball u (dist u v) ∩ Metric.ball v (dist u v)

def innerCube3 (r : ℝ) : Set Point3 :=
  {x | ∀ i : Fin 3, x i ∈ Set.Icc r (1 - r)}

theorem ball_subset_unitCube3 {x : Point3} {r : ℝ} (hx : x ∈ innerCube3 r) :
    Metric.ball x r ⊆ unitCube3 := by
  intro y hy i
  have hcoord : |y i - x i| ≤ dist y x := by
    have := PiLp.norm_apply_le (y - x) i
    simpa [dist_eq_norm, Real.norm_eq_abs] using this
  have hlt : dist y x < r := Metric.mem_ball.mp hy
  have hxi := hx i
  have habs := abs_le.mp (le_trans hcoord (le_of_lt hlt))
  exact ⟨by linarith [hxi.1, habs.1], by linarith [hxi.2, habs.2]⟩

theorem closedBall_subset_unitCube3 {x : Point3} {r : ℝ} (hx : x ∈ innerCube3 r) :
    Metric.closedBall x r ⊆ unitCube3 := by
  intro y hy i
  have hcoord : |y i - x i| ≤ dist y x := by
    have := PiLp.norm_apply_le (y - x) i
    simpa [dist_eq_norm, Real.norm_eq_abs] using this
  have hle : dist y x ≤ r := Metric.mem_closedBall.mp hy
  have hxi := hx i
  have habs := abs_le.mp (le_trans hcoord hle)
  exact ⟨by linarith [hxi.1, habs.1], by linarith [hxi.2, habs.2]⟩

theorem volume_innerCube3 {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1) :
    volume (innerCube3 r) = ENNReal.ofReal ((1 - 2 * r) ^ 3) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hpre : innerCube3 r = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin 3 => Set.Icc r (1 - r)) := by
    ext x
    simp only [innerCube3, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [hpre, h1.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin 3 => Set.Icc r (1 - r)) = _
  rw [Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc]
  rw [← ENNReal.ofReal_pow (by linarith)]
  congr 2; ring

theorem innerCube3_measurableSet (r : ℝ) : MeasurableSet (innerCube3 r) := by
  have : innerCube3 r = ⋂ i : Fin 3, (fun x : Point3 => x i) ⁻¹' Icc r (1 - r) := by
    ext x; simp [innerCube3]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable


def openBox3D (b : ℕ × ℕ × ℕ × ℕ × ℕ) : Set Point3 :=
  { p : Point3 |
    -((b.2.1 : ℝ) / 200) < p 0 ∧ p 0 < -((b.1 : ℝ) / 200) ∧
    (b.2.2.1 : ℝ) / 200 < p 1 ∧ p 1 < (b.2.2.2.1 : ℝ) / 200 ∧
    -((b.2.2.2.2 : ℝ) / 200) < p 2 ∧ p 2 < (b.2.2.2.2 : ℝ) / 200 }

lemma openBox3D_measurableSet (b : ℕ × ℕ × ℕ × ℕ × ℕ) : MeasurableSet (openBox3D b) := by
  have h : openBox3D b =
      ((fun p : Point3 => p 0) ⁻¹' Ioo (-((b.2.1 : ℝ) / 200)) (-((b.1 : ℝ) / 200))) ∩
      ((fun p : Point3 => p 1) ⁻¹' Ioo ((b.2.2.1 : ℝ) / 200) ((b.2.2.2.1 : ℝ) / 200)) ∩
      ((fun p : Point3 => p 2) ⁻¹' Ioo (-((b.2.2.2.2 : ℝ) / 200)) ((b.2.2.2.2 : ℝ) / 200)) := by
    ext p; simp [openBox3D, Set.mem_Ioo, and_assoc]
  rw [h]
  exact ((measurableSet_Ioo.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
    (measurableSet_Ioo.preimage (EuclideanSpace.proj 1).continuous.measurable)).inter
    (measurableSet_Ioo.preimage (EuclideanSpace.proj 2).continuous.measurable)

lemma volume_openBox3D (b : ℕ × ℕ × ℕ × ℕ × ℕ) (hv : boxValid b = true) :
    volume (openBox3D b) =
      ENNReal.ofReal ((((b.2.1 - b.1) * (b.2.2.2.1 - b.2.2.1) * (2 * b.2.2.2.2) : ℕ) : ℝ) / (vol3DDen : ℝ)) := by
  unfold boxValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨hu, hz⟩, _⟩, hy⟩, _⟩, _⟩, _⟩ := hv
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  let I : Fin 3 → Set ℝ := ![
    Ioo (-((b.2.1 : ℝ) / 200)) (-((b.1 : ℝ) / 200)),
    Ioo ((b.2.2.1 : ℝ) / 200) ((b.2.2.2.1 : ℝ) / 200),
    Ioo (-((b.2.2.2.2 : ℝ) / 200)) ((b.2.2.2.2 : ℝ) / 200)
  ]
  have hpre : openBox3D b = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' Set.univ.pi I := by
    ext p
    simp only [openBox3D, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · rintro ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩ i
      fin_cases i
      · exact ⟨hx0, hx1⟩
      · exact ⟨hy0, hy1⟩
      · exact ⟨hz0, hz1⟩
    · intro h
      have h0 := h 0; have h1' := h 1; have h2 := h 2
      exact ⟨h0.1, h0.2, h1'.1, h1'.2, h2.1, h2.2⟩
  rw [hpre, h1.measure_preimage (MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ioo).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) (Set.univ.pi I) = _
  rw [Measure.pi_pi, Fin.prod_univ_three]
  simp only [I, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Real.volume_Ioo]
  have hdx : 0 ≤ -((b.1 : ℝ) / 200) - -((b.2.1 : ℝ) / 200) := by
    have : (b.1 : ℝ) ≤ (b.2.1 : ℝ) := Nat.cast_le.mpr (le_of_lt hu); linarith
  have hdy : 0 ≤ (b.2.2.2.1 : ℝ) / 200 - (b.2.2.1 : ℝ) / 200 := by
    have : (b.2.2.1 : ℝ) ≤ (b.2.2.2.1 : ℝ) := Nat.cast_le.mpr (le_of_lt hy); linarith
  have hdz : 0 ≤ (b.2.2.2.2 : ℝ) / 200 - -((b.2.2.2.2 : ℝ) / 200) := by
    have : (0 : ℝ) ≤ (b.2.2.2.2 : ℝ) / 200 := by positivity
    linarith
  rw [← ENNReal.ofReal_mul hdx, ← ENNReal.ofReal_mul (mul_nonneg hdx hdy)]
  congr 1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_lt hu), Nat.cast_sub (le_of_lt hy)]
  unfold vol3DDen; push_cast; ring

lemma absDiff_sq_cast (a b : ℕ) : ((absDiff a b : ℕ) : ℝ) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  unfold absDiff
  split_ifs with h
  · rw [Nat.cast_sub h]; ring
  · rw [Nat.cast_sub (le_of_not_ge h)]

lemma openBox3D_geom {b : ℕ × ℕ × ℕ × ℕ × ℕ} (hv : boxValid b = true)
    {p : Point3} (hp : p ∈ openBox3D b) :
    p 0 < 0 ∧ |p 2| < p 1 ∧
    dist p (WithLp.toLp 2 ![0, (71 : ℝ) / 100, 0]) < 1 / 2 ∧
    dist p (WithLp.toLp 2 ![-(1 / 2 : ℝ), 0, 0]) < 1 ∧
    1 ≤ dist p (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0]) := by
  unfold boxValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨hu, hz⟩, hzy⟩, hy⟩, hball_yc⟩, hball_u⟩, hlune⟩ := hv
  obtain ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩ := hp
  have hb1_nn : (0 : ℝ) ≤ (b.1 : ℝ) / 200 := by positivity
  have hp0_neg : p 0 < 0 := by linarith
  have hp2_lt : |p 2| < p 1 := by
    rw [abs_lt]
    have hzyR : (b.2.2.2.2 : ℝ) / 200 ≤ (b.2.2.1 : ℝ) / 200 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hzy) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hsq_x : (p 0) ^ 2 < ((b.2.1 : ℝ) / 200) ^ 2 := by nlinarith
  have hsq_z : (p 2) ^ 2 < ((b.2.2.2.2 : ℝ) / 200) ^ 2 := by nlinarith
  have hdist_yc : dist p (WithLp.toLp 2 ![0, (71 : ℝ) / 100, 0]) < 1 / 2 := by
    rw [← sq_lt_sq₀ (dist_nonneg) (by norm_num), dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_zero]
    have hdy_max : (p 1 - 71 / 100) ^ 2 ≤
        max (((b.2.2.1 : ℝ) / 200 - 71 / 100) ^ 2) (((b.2.2.2.1 : ℝ) / 200 - 71 / 100) ^ 2) := by
      rcases le_or_gt (p 1) (71 / 100 : ℝ) with hsign | hsign
      · exact le_trans (by nlinarith) (le_max_left _ _)
      · exact le_trans (by nlinarith) (le_max_right _ _)
    have hdy_nat : max (((b.2.2.1 : ℝ) / 200 - 71 / 100) ^ 2) (((b.2.2.2.1 : ℝ) / 200 - 71 / 100) ^ 2) =
        ((Nat.max (absDiff b.2.2.1 ycI * absDiff b.2.2.1 ycI)
          (absDiff b.2.2.2.1 ycI * absDiff b.2.2.2.1 ycI) : ℕ) : ℝ) / 40000 := by
      have hc1 : ((absDiff b.2.2.1 ycI * absDiff b.2.2.1 ycI : ℕ) : ℝ) / 40000 =
          ((b.2.2.1 : ℝ) / 200 - 71 / 100) ^ 2 := by
        rw [Nat.cast_mul, ← sq, absDiff_sq_cast]; unfold ycI; push_cast; ring
      have hc2 : ((absDiff b.2.2.2.1 ycI * absDiff b.2.2.2.1 ycI : ℕ) : ℝ) / 40000 =
          ((b.2.2.2.1 : ℝ) / 200 - 71 / 100) ^ 2 := by
        rw [Nat.cast_mul, ← sq, absDiff_sq_cast]; unfold ycI; push_cast; ring
      rw [← hc1, ← hc2, Nat.cast_max]
      rcases le_total ((absDiff b.2.2.1 ycI * absDiff b.2.2.1 ycI : ℕ) : ℝ)
          ((absDiff b.2.2.2.1 ycI * absDiff b.2.2.2.1 ycI : ℕ) : ℝ) with h | h
      · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (by norm_num))]
      · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (by norm_num))]
    have hnatR : ((b.2.1 : ℝ) / 200) ^ 2 +
        ((Nat.max (absDiff b.2.2.1 ycI * absDiff b.2.2.1 ycI)
          (absDiff b.2.2.2.1 ycI * absDiff b.2.2.2.1 ycI) : ℕ) : ℝ) / 40000 +
        ((b.2.2.2.2 : ℝ) / 200) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have h0 : ((b.2.1 * b.2.1 +
          Nat.max (absDiff b.2.2.1 ycI * absDiff b.2.2.1 ycI)
            (absDiff b.2.2.2.1 ycI * absDiff b.2.2.2.1 ycI) +
          b.2.2.2.2 * b.2.2.2.2 : ℕ) : ℝ) ≤ ((hBox * hBox : ℕ) : ℝ) := Nat.cast_le.mpr hball_yc
      simp only [Nat.cast_add, Nat.cast_mul] at h0
      have hhBox : (hBox : ℝ) = 100 := by unfold hBox; norm_num
      rw [hhBox] at h0
      linarith only [h0, show ((b.2.1 : ℝ) / 200) ^ 2 = (b.2.1 : ℝ) * (b.2.1 : ℝ) / 40000 by ring,
        show ((b.2.2.2.2 : ℝ) / 200) ^ 2 = (b.2.2.2.2 : ℝ) * (b.2.2.2.2 : ℝ) / 40000 by ring]
    rw [hdy_nat] at hdy_max
    linarith only [hsq_x, hsq_z, hdy_max, hnatR]
  have hdist_u : dist p (WithLp.toLp 2 ![-(1 / 2 : ℝ), 0, 0]) < 1 := by
    rw [← sq_lt_sq₀ (dist_nonneg) (by norm_num), dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_zero, sub_neg_eq_add]
    have hdu_max : (p 0 + 1 / 2) ^ 2 ≤
        max ((1 / 2 - (b.1 : ℝ) / 200) ^ 2) ((1 / 2 - (b.2.1 : ℝ) / 200) ^ 2) := by
      rcases le_or_gt (0 : ℝ) (p 0 + 1 / 2) with hsign | hsign
      · exact le_trans (by nlinarith) (le_max_left _ _)
      · exact le_trans (by nlinarith) (le_max_right _ _)
    have hdu_nat : max ((1 / 2 - (b.1 : ℝ) / 200) ^ 2) ((1 / 2 - (b.2.1 : ℝ) / 200) ^ 2) =
        ((Nat.max (absDiff hBox b.1 * absDiff hBox b.1)
          (absDiff hBox b.2.1 * absDiff hBox b.2.1) : ℕ) : ℝ) / 40000 := by
      have hc1 : ((absDiff hBox b.1 * absDiff hBox b.1 : ℕ) : ℝ) / 40000 = (1 / 2 - (b.1 : ℝ) / 200) ^ 2 := by
        rw [Nat.cast_mul, ← sq, absDiff_sq_cast]; unfold hBox; push_cast; ring
      have hc2 : ((absDiff hBox b.2.1 * absDiff hBox b.2.1 : ℕ) : ℝ) / 40000 = (1 / 2 - (b.2.1 : ℝ) / 200) ^ 2 := by
        rw [Nat.cast_mul, ← sq, absDiff_sq_cast]; unfold hBox; push_cast; ring
      rw [← hc1, ← hc2, Nat.cast_max]
      rcases le_total ((absDiff hBox b.1 * absDiff hBox b.1 : ℕ) : ℝ)
          ((absDiff hBox b.2.1 * absDiff hBox b.2.1 : ℕ) : ℝ) with h | h
      · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (by norm_num))]
      · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (by norm_num))]
    have hsq_y : (p 1) ^ 2 < ((b.2.2.2.1 : ℝ) / 200) ^ 2 := by
      have hp1_pos : 0 < p 1 := lt_of_le_of_lt (by positivity) hy0
      exact pow_lt_pow_left₀ hy1 (le_of_lt hp1_pos) (by decide)
    have hnatR : ((Nat.max (absDiff hBox b.1 * absDiff hBox b.1)
          (absDiff hBox b.2.1 * absDiff hBox b.2.1) : ℕ) : ℝ) / 40000 +
        ((b.2.2.2.1 : ℝ) / 200) ^ 2 + ((b.2.2.2.2 : ℝ) / 200) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      have h0 : ((Nat.max (absDiff hBox b.1 * absDiff hBox b.1)
          (absDiff hBox b.2.1 * absDiff hBox b.2.1) +
          b.2.2.2.1 * b.2.2.2.1 + b.2.2.2.2 * b.2.2.2.2 : ℕ) : ℝ) ≤ ((boxDen * boxDen : ℕ) : ℝ) :=
        Nat.cast_le.mpr hball_u
      simp only [Nat.cast_add, Nat.cast_mul] at h0
      have hden : (boxDen : ℝ) = 200 := by unfold boxDen; norm_num
      rw [hden] at h0
      linarith only [h0, show ((b.2.2.2.1 : ℝ) / 200) ^ 2 = (b.2.2.2.1 : ℝ) * (b.2.2.2.1 : ℝ) / 40000 by ring,
        show ((b.2.2.2.2 : ℝ) / 200) ^ 2 = (b.2.2.2.2 : ℝ) * (b.2.2.2.2 : ℝ) / 40000 by ring]
    rw [hdu_nat] at hdu_max
    linarith only [hdu_max, hsq_y, hsq_z, hnatR]
  have hdist_v : 1 ≤ dist p (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0]) := by
    rw [← sq_le_sq₀ (by norm_num) (dist_nonneg), dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_zero]
    have hx_ge : (1 / 2 + (b.1 : ℝ) / 200) ^ 2 ≤ (p 0 - 1 / 2) ^ 2 := by nlinarith
    have hy_ge : ((b.2.2.1 : ℝ) / 200) ^ 2 ≤ (p 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (le_of_lt hy0) 2
    have hnatR : (1 : ℝ) ^ 2 ≤ (1 / 2 + (b.1 : ℝ) / 200) ^ 2 + ((b.2.2.1 : ℝ) / 200) ^ 2 := by
      have h0 : ((boxDen * boxDen : ℕ) : ℝ) ≤
          (((hBox + b.1) * (hBox + b.1) + b.2.2.1 * b.2.2.1 : ℕ) : ℝ) := Nat.cast_le.mpr hlune
      simp only [Nat.cast_add, Nat.cast_mul] at h0
      have hden : (boxDen : ℝ) = 200 := by unfold boxDen; norm_num
      have hhBox : (hBox : ℝ) = 100 := by unfold hBox; norm_num
      rw [hden, hhBox] at h0
      linarith only [h0,
        show (1 / 2 + (b.1 : ℝ) / 200) ^ 2 = ((100 : ℝ) + (b.1 : ℝ)) * (100 + (b.1 : ℝ)) / 40000 by ring,
        show ((b.2.2.1 : ℝ) / 200) ^ 2 = (b.2.2.1 : ℝ) * (b.2.2.1 : ℝ) / 40000 by ring]
    linarith only [hx_ge, hy_ge, hnatR, sq_nonneg (p 2)]
  exact ⟨hp0_neg, hp2_lt, hdist_yc, hdist_u, hdist_v⟩

lemma openBox3D_disjoint {a b : ℕ × ℕ × ℕ × ℕ × ℕ} (h : boxesDisj a b = true) :
    Disjoint (openBox3D a) (openBox3D b) := by
  unfold boxesDisj at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rw [Set.disjoint_left]
  intro p hpa hpb
  rcases h with ((h1 | h2) | h3) | h4
  · have : (b.2.1 : ℝ) ≤ (a.1 : ℝ) := Nat.cast_le.mpr h1
    linarith [hpa.2.1, hpb.1]
  · have : (a.2.1 : ℝ) ≤ (b.1 : ℝ) := Nat.cast_le.mpr h2
    linarith [hpa.1, hpb.2.1]
  · have : (a.2.2.2.1 : ℝ) ≤ (b.2.2.1 : ℝ) := Nat.cast_le.mpr h3
    linarith [hpa.2.2.2.1, hpb.2.2.1]
  · have : (b.2.2.2.1 : ℝ) ≤ (a.2.2.1 : ℝ) := Nat.cast_le.mpr h4
    linarith [hpa.2.2.1, hpb.2.2.2.1]

def canonBoxUnion (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Set Point3 :=
  ⋃ b ∈ L, openBox3D b

lemma canonBoxUnion_measurableSet : ∀ L : List (ℕ × ℕ × ℕ × ℕ × ℕ),
    MeasurableSet (canonBoxUnion L)
  | [] => by simp [canonBoxUnion]
  | b :: rest => by
    have hsplit : canonBoxUnion (b :: rest) = openBox3D b ∪ canonBoxUnion rest := by
      ext p; simp [canonBoxUnion]
    rw [hsplit]
    exact (openBox3D_measurableSet b).union (canonBoxUnion_measurableSet rest)

lemma volume_canonBoxUnion :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ × ℕ),
      L.all boxValid = true → allPairsDisj L = true →
      volume (canonBoxUnion L) = ENNReal.ofReal ((boxVolSum L : ℝ) / (vol3DDen : ℝ))
  | [], _, _ => by simp [canonBoxUnion, boxVolSum]
  | b :: rest, hval, hdisj => by
    simp only [List.all_cons, Bool.and_eq_true] at hval
    unfold allPairsDisj at hdisj
    simp only [Bool.and_eq_true] at hdisj
    have hsplit : canonBoxUnion (b :: rest) = openBox3D b ∪ canonBoxUnion rest := by
      ext p; simp [canonBoxUnion]
    have hdj : Disjoint (openBox3D b) (canonBoxUnion rest) := by
      rw [Set.disjoint_left]
      intro p hpb hpr
      simp only [canonBoxUnion, Set.mem_iUnion] at hpr
      obtain ⟨b', hb', hpb'⟩ := hpr
      have hbd : boxesDisj b b' = true := (List.all_eq_true.mp hdisj.1) b' hb'
      exact Set.disjoint_left.mp (openBox3D_disjoint hbd) hpb hpb'
    rw [hsplit, measure_union hdj (canonBoxUnion_measurableSet rest),
        volume_openBox3D b hval.1, volume_canonBoxUnion rest hval.2 hdisj.2]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rcases b with ⟨u0, u1, y0, y1, z1⟩
    simp only [boxVolSum]; push_cast; ring

def canonA0 : Set Point3 := canonBoxUnion bypassBoxes

theorem volume_canonA0 : volume canonA0 = ENNReal.ofReal v4R := by
  unfold canonA0 v4R
  rw [volume_canonBoxUnion bypassBoxes bypassBoxes_valid bypassBoxes_disj, bypassBoxes_vol]

theorem canonA0_measurableSet : MeasurableSet canonA0 :=
  canonBoxUnion_measurableSet bypassBoxes

theorem canonA0_geom {p : Point3} (hp : p ∈ canonA0) :
    p 0 < 0 ∧ |p 2| < p 1 ∧
    dist p (WithLp.toLp 2 ![0, (71 : ℝ) / 100, 0]) < 1 / 2 ∧
    dist p (WithLp.toLp 2 ![-(1 / 2 : ℝ), 0, 0]) < 1 ∧
    1 ≤ dist p (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0]) := by
  simp only [canonA0, canonBoxUnion, Set.mem_iUnion] at hp
  obtain ⟨b, hb, hpb⟩ := hp
  exact openBox3D_geom ((List.all_eq_true.mp bypassBoxes_valid) b hb) hpb


noncomputable def mkOrtho3 (f : Point3 →ₗ[ℝ] Point3) (hnorm : ∀ x, ‖f x‖ = ‖x‖) :
    Point3 ≃ₗᵢ[ℝ] Point3 :=
  let li : Point3 →ₗᵢ[ℝ] Point3 := ⟨f, hnorm⟩
  LinearIsometryEquiv.ofSurjective li (LinearMap.injective_iff_surjective.mp li.injective)

noncomputable def reflX : Point3 ≃ₗᵢ[ℝ] Point3 :=
  mkOrtho3
    { toFun := fun p => WithLp.toLp 2 ![-p 0, p 1, p 2]
      map_add' := fun x y => by
        ext i; fin_cases i
        · simp; ring
        · simp
        · simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_neg] }
    (fun x => by
      change ‖(WithLp.toLp 2 ![-x 0, x 1, x 2] : Point3)‖ = ‖x‖
      have hsq : ‖(WithLp.toLp 2 ![-x 0, x 1, x 2] : Point3)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-x 0, x 1, x 2] : Point3), norm_nonneg x])

noncomputable def rotSec : Fin 4 → (Point3 ≃ₗᵢ[ℝ] Point3)
  | 0 => LinearIsometryEquiv.refl ℝ Point3
  | 1 => mkOrtho3
      { toFun := fun p => WithLp.toLp 2 ![p 0, -p 1, p 2]
        map_add' := fun x y => by
          ext i; fin_cases i
          · simp
          · simp; ring
          · simp
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_neg] }
      (fun x => by
        change ‖(WithLp.toLp 2 ![x 0, -x 1, x 2] : Point3)‖ = ‖x‖
        have hsq : ‖(WithLp.toLp 2 ![x 0, -x 1, x 2] : Point3)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
          simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, -x 1, x 2] : Point3), norm_nonneg x])
  | 2 => mkOrtho3
      { toFun := fun p => WithLp.toLp 2 ![p 0, p 2, p 1]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun c x => by ext i; fin_cases i <;> simp }
      (fun x => by
        change ‖(WithLp.toLp 2 ![x 0, x 2, x 1] : Point3)‖ = ‖x‖
        have hsq : ‖(WithLp.toLp 2 ![x 0, x 2, x 1] : Point3)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
          simp [Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 2, x 1] : Point3), norm_nonneg x])
  | 3 => mkOrtho3
      { toFun := fun p => WithLp.toLp 2 ![p 0, p 2, -p 1]
        map_add' := fun x y => by
          ext i; fin_cases i
          · simp
          · simp
          · simp; ring
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_neg] }
      (fun x => by
        change ‖(WithLp.toLp 2 ![x 0, x 2, -x 1] : Point3)‖ = ‖x‖
        have hsq : ‖(WithLp.toLp 2 ![x 0, x 2, -x 1] : Point3)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
          simp [Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 2, -x 1] : Point3), norm_nonneg x])

private lemma rotSec_apply_0 (s : Fin 4) (p : Point3) : (rotSec s p) 0 = p 0 := by
  fin_cases s <;> simp [rotSec, mkOrtho3]

private lemma rotSec_fix_axis (s : Fin 4) (a : ℝ) :
    rotSec s (WithLp.toLp 2 ![a, 0, 0]) = WithLp.toLp 2 ![a, 0, 0] := by
  fin_cases s <;> (ext i; fin_cases i <;> simp [rotSec, mkOrtho3])

private lemma reflX_comm_rotSec (s : Fin 4) (p : Point3) :
    reflX (rotSec s p) = rotSec s (reflX p) := by
  fin_cases s <;> (ext i; fin_cases i <;> simp [rotSec, reflX, mkOrtho3])

private lemma reflX_axis (a : ℝ) :
    reflX (WithLp.toLp 2 ![a, 0, 0]) = WithLp.toLp 2 ![-a, 0, 0] := by
  ext i; fin_cases i <;> simp [reflX, mkOrtho3]

private lemma reflX_fix_yz (y : ℝ) :
    reflX (WithLp.toLp 2 ![0, y, 0]) = WithLp.toLp 2 ![0, y, 0] := by
  ext i; fin_cases i <;> simp [reflX, mkOrtho3]

private lemma rotSec_sector_disjoint {s1 s2 : Fin 4} (hne : s1 ≠ s2) :
    Disjoint ((rotSec s1) '' canonA0) ((rotSec s2) '' canonA0) := by
  rw [Set.disjoint_left]
  rintro q ⟨p1, hp1, rfl⟩ ⟨p2, hp2, heq⟩
  have h1 := (canonA0_geom hp1).2.1
  have h2 := (canonA0_geom hp2).2.1
  have hc1 := congrArg (fun v : Point3 => v 1) heq
  have hc2 := congrArg (fun v : Point3 => v 2) heq
  fin_cases s1 <;> fin_cases s2
  all_goals first
    | exact absurd rfl hne
    | (simp [rotSec, mkOrtho3] at hc1 hc2; rw [abs_lt] at h1 h2; linarith)


theorem exists_bypass_sectors (u v : Point3) (huv : u ≠ v) :
    ∃ A B : Fin 4 → Set Point3,
      (∀ s, MeasurableSet (A s) ∧ MeasurableSet (B s)) ∧
      (∀ s, volume (A s) = ENNReal.ofReal (v4R * dist u v ^ 3) ∧
            volume (B s) = ENNReal.ofReal (v4R * dist u v ^ 3)) ∧
      (∀ s, Disjoint (A s) (openLune u v) ∧ Disjoint (B s) (openLune u v)) ∧
      (∀ s1 s2, Disjoint (A s1) (B s2)) ∧
      (∀ s1 s2, s1 ≠ s2 → Disjoint (A s1) (A s2) ∧ Disjoint (B s1) (B s2)) ∧
      (∀ s, A s ⊆ Metric.ball u (dist u v) ∧ B s ⊆ Metric.ball v (dist u v)) ∧
      (∀ s, ∀ p ∈ A s, ∀ q ∈ B s,
        dist u p < dist u v ∧ dist p q < dist u v ∧ dist q v < dist u v) := by
  set d := dist u v
  have hd_pos : 0 < d := dist_pos.mpr huv
  set m : Point3 := (1 / 2 : ℝ) • (u + v)
  set dir : Point3 := (1 / d) • (v - u)
  have hdir_norm : ‖dir‖ = 1 := by
    dsimp only [dir]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd_pos), ← dist_eq_norm',
        one_div_mul_cancel hd_pos.ne']
  obtain ⟨Φ, hΦ⟩ := exists_ortho_e0 dir hdir_norm
  let T : Point3 → Point3 := fun p => m + d • Φ p
  have hT_dist : ∀ p q : Point3, dist (T p) (T q) = d * dist p q := by
    intro p q
    dsimp only [T]
    rw [dist_add_left, dist_smul₀, Φ.dist_map, Real.norm_eq_abs, abs_of_pos hd_pos]
  have hT_inj : Function.Injective T := by
    intro p q h
    have : d * dist p q = 0 := by rw [← hT_dist, h, dist_self]
    have h0 : dist p q = 0 := (mul_eq_zero.mp this).resolve_left hd_pos.ne'
    exact dist_eq_zero.mp h0
  have hTu : T (WithLp.toLp 2 ![-(1 / 2 : ℝ), 0, 0]) = u := by
    dsimp only [T]
    have hvec : (WithLp.toLp 2 ![-(1 / 2 : ℝ), 0, 0] : Point3) =
        (-(1 / 2 : ℝ)) • WithLp.toLp 2 ![(1 : ℝ), 0, 0] := by
      ext i; fin_cases i <;> simp
    rw [hvec, map_smul, hΦ, smul_smul]
    dsimp only [m, dir]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hd_pos.ne']; ring
  have hTv : T (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0]) = v := by
    dsimp only [T]
    have hvec : (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0] : Point3) =
        (1 / 2 : ℝ) • WithLp.toLp 2 ![(1 : ℝ), 0, 0] := by
      ext i; fin_cases i <;> simp
    rw [hvec, map_smul, hΦ, smul_smul]
    dsimp only [m, dir]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hd_pos.ne']; ring
  have hlin_meas : ∀ (E : Point3 ≃ₗᵢ[ℝ] Point3) (S : Set Point3),
      MeasurableSet S → MeasurableSet (E '' S) := by
    intro E S hS
    have hpre : E '' S = E.symm ⁻¹' S := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy, E.symm_apply_apply]; exact hx,
        fun hy => ⟨E.symm y, hy, E.apply_symm_apply y⟩⟩
    rw [hpre]
    exact hS.preimage E.symm.continuous.measurable
  have hlin_vol : ∀ (E : Point3 ≃ₗᵢ[ℝ] Point3) (S : Set Point3),
      volume (E '' S) = volume S := by
    intro E S
    have hpre : E '' S = E.symm.toHomeomorph.toMeasurableEquiv ⁻¹' S := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy]; exact (E.symm_apply_apply x).symm ▸ hx,
        fun hy => ⟨E.symm y, hy, E.apply_symm_apply y⟩⟩
    rw [hpre]
    exact E.symm.measurePreserving.measure_preimage_equiv
      (f := E.symm.toHomeomorph.toMeasurableEquiv) S
  have hT_meas : ∀ S : Set Point3, MeasurableSet S → MeasurableSet (T '' S) := by
    intro S hS
    let T_eq : Point3 ≃ᵐ Point3 :=
      Φ.toHomeomorph.toMeasurableEquiv.trans
        ((Homeomorph.smulOfNeZero d hd_pos.ne').toMeasurableEquiv.trans
          (Homeomorph.addLeft m).toMeasurableEquiv)
    have hpre : T '' S = T_eq.symm ⁻¹' S := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, hxy⟩
        have hx' : T_eq x = y := hxy
        rw [← hx', T_eq.symm_apply_apply]; exact hx
      · intro hy
        exact ⟨T_eq.symm y, hy, T_eq.apply_symm_apply y⟩
    rw [hpre]
    exact T_eq.symm.measurable hS
  have hT_vol : ∀ S : Set Point3,
      volume (T '' S) = ENNReal.ofReal (d ^ 3) * volume S := by
    intro S
    have himg : T '' S = (fun x => (-m) + x) ⁻¹' (d • (Φ '' S)) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage, Set.mem_smul_set, T]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Φ x, ⟨x, hx, rfl⟩, by abel⟩
      · rintro ⟨w, ⟨x, hx, rfl⟩, hw⟩
        refine ⟨x, hx, ?_⟩
        have h1 : m + (-m + y) = y := by abel
        rw [hw, h1]
    have hrank : Module.finrank ℝ Point3 = 3 := by
      simp [Point3]
    rw [himg, measure_preimage_add, Measure.addHaar_smul, hrank, abs_of_pos (pow_pos hd_pos 3), hlin_vol Φ S]
  let A : Fin 4 → Set Point3 := fun s => T '' ((rotSec s) '' canonA0)
  let B : Fin 4 → Set Point3 := fun s => T '' (reflX '' ((rotSec s) '' canonA0))
  have hA_meas : ∀ s, MeasurableSet (A s) := fun s =>
    hT_meas _ (hlin_meas (rotSec s) canonA0 canonA0_measurableSet)
  have hB_meas : ∀ s, MeasurableSet (B s) := fun s =>
    hT_meas _ (hlin_meas reflX _ (hlin_meas (rotSec s) canonA0 canonA0_measurableSet))
  refine ⟨A, B, fun s => ⟨hA_meas s, hB_meas s⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro s
    have hvolA : volume ((rotSec s) '' canonA0) = ENNReal.ofReal v4R := by
      rw [hlin_vol (rotSec s) canonA0, volume_canonA0]
    have hvolB : volume (reflX '' ((rotSec s) '' canonA0)) = ENNReal.ofReal v4R := by
      rw [hlin_vol reflX _, hvolA]
    constructor
    · dsimp only [A]
      rw [hT_vol _, hvolA, ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hd_pos) 3), mul_comm]
    · dsimp only [B]
      rw [hT_vol _, hvolB, ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hd_pos) 3), mul_comm]
  ·
    intro s
    constructor
    · rw [Set.disjoint_left]
      rintro x ⟨q, ⟨p, hp, rfl⟩, rfl⟩ hlu
      have hdv : dist (T (rotSec s p)) v < d := Metric.mem_ball.mp hlu.2
      rw [← hTv, hT_dist, ← rotSec_fix_axis s (1 / 2), (rotSec s).dist_map] at hdv
      have hge := (canonA0_geom hp).2.2.2.2
      nlinarith
    · rw [Set.disjoint_left]
      rintro x ⟨q, ⟨r, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩ hlu
      have hdu : dist (T (reflX (rotSec s p))) u < d := Metric.mem_ball.mp hlu.1
      rw [← hTu, hT_dist, reflX_comm_rotSec, ← rotSec_fix_axis s (-(1 / 2)), (rotSec s).dist_map] at hdu
      have hax : (WithLp.toLp 2 ![-(1 / 2 : ℝ), 0, 0] : Point3) = reflX (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0]) := by
        rw [reflX_axis]
      rw [hax, reflX.dist_map] at hdu
      have hge := (canonA0_geom hp).2.2.2.2
      nlinarith
  ·
    intro s1 s2
    rw [Set.disjoint_left]
    rintro x ⟨q1, ⟨p1, hp1, rfl⟩, rfl⟩ ⟨q2, ⟨r2, ⟨p2, hp2, rfl⟩, rfl⟩, heq⟩
    have hq := hT_inj heq
    have hc0 := congrArg (fun w : Point3 => w 0) hq
    rw [rotSec_apply_0, reflX_comm_rotSec, rotSec_apply_0] at hc0
    have hneg1 := (canonA0_geom hp1).1
    have hneg2 := (canonA0_geom hp2).1
    have href : (reflX p2) 0 = -p2 0 := by simp [reflX, mkOrtho3]
    linarith
  ·
    intro s1 s2 hne
    have hdj := rotSec_sector_disjoint hne
    constructor
    · dsimp only [A]
      exact Set.disjoint_left.mpr fun _ ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩ =>
        Set.disjoint_left.mp hdj (by rwa [hT_inj (hxz.trans hyz.symm)] at hx) hy
    · dsimp only [B]
      exact Set.disjoint_left.mpr fun _ ⟨_, ⟨x, hx, rfl⟩, hxz⟩ ⟨_, ⟨y, hy, rfl⟩, hyz⟩ =>
        Set.disjoint_left.mp hdj (by rwa [reflX.injective (hT_inj (hxz.trans hyz.symm))] at hx) hy
  ·
    intro s
    constructor
    · rintro x ⟨q, ⟨p, hp, rfl⟩, rfl⟩
      rw [Metric.mem_ball, ← hTu, hT_dist, ← rotSec_fix_axis s (-(1 / 2)), (rotSec s).dist_map]
      have hlt := (canonA0_geom hp).2.2.2.1
      nlinarith
    · rintro x ⟨q, ⟨r, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      rw [Metric.mem_ball, ← hTv, hT_dist, reflX_comm_rotSec, ← rotSec_fix_axis s (1 / 2), (rotSec s).dist_map]
      have hax : (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0] : Point3) = reflX (WithLp.toLp 2 ![-(1 / 2 : ℝ), 0, 0]) := by
        rw [reflX_axis]; simp
      rw [hax, reflX.dist_map]
      have hlt := (canonA0_geom hp).2.2.2.1
      nlinarith
  ·
    intro s x hx y hy
    rcases hx with ⟨_, ⟨p1, hp1, rfl⟩, rfl⟩
    rcases hy with ⟨_, ⟨_, ⟨p2, hp2, rfl⟩, rfl⟩, rfl⟩
    have h1 : dist u (T (rotSec s p1)) < d := by
      rw [dist_comm, ← hTu, hT_dist, ← rotSec_fix_axis s (-(1 / 2)), (rotSec s).dist_map]
      nlinarith [(canonA0_geom hp1).2.2.2.1]
    have h3 : dist (T (reflX (rotSec s p2))) v < d := by
      rw [← hTv, hT_dist, reflX_comm_rotSec, ← rotSec_fix_axis s (1 / 2), (rotSec s).dist_map]
      have hax : (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0] : Point3) = reflX (WithLp.toLp 2 ![-(1 / 2 : ℝ), 0, 0]) := by
        rw [reflX_axis]; simp
      rw [hax, reflX.dist_map]
      nlinarith [(canonA0_geom hp2).2.2.2.1]
    have h2 : dist (T (rotSec s p1)) (T (reflX (rotSec s p2))) < d := by
      rw [hT_dist, reflX_comm_rotSec, (rotSec s).dist_map]
      let c : Point3 := WithLp.toLp 2 ![0, (71 : ℝ) / 100, 0]
      have hd1 : dist p1 c < 1 / 2 := (canonA0_geom hp1).2.2.1
      have hd2 : dist (reflX p2) c < 1 / 2 := by
        dsimp only [c]
        rw [← reflX_fix_yz ((71 : ℝ) / 100), reflX.dist_map]
        exact (canonA0_geom hp2).2.2.1
      have htri : dist p1 (reflX p2) < 1 := by
        calc dist p1 (reflX p2) ≤ dist p1 c + dist c (reflX p2) := dist_triangle _ _ _
          _ = dist p1 c + dist (reflX p2) c := by rw [dist_comm c]
          _ < 1 / 2 + 1 / 2 := add_lt_add hd1 hd2
          _ = 1 := by norm_num
      nlinarith
    exact ⟨h1, h2, h3⟩

end Poisson109b
