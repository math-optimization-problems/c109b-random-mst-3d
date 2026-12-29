module

public import Poisson109b.CertCore
public import Poisson109b.IsoStitch
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace Poisson109b

open Set Filter MeasureTheory


theorem scaleS_eq : (scaleS : ℝ) = (2 : ℝ) ^ (48 : ℕ) := by
  unfold scaleS; norm_num

theorem scaleS_pos : (0 : ℝ) < (scaleS : ℝ) := by
  unfold scaleS; norm_num

theorem scaleS_ne : (scaleS : ℝ) ≠ 0 := ne_of_gt scaleS_pos

theorem ratLo_le (n d : ℕ) (hd : 0 < d) :
    (ratLo n d : ℝ) / (scaleS : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_div_iff₀ scaleS_pos hdR]
  have h1 : ratLo n d * d ≤ n * scaleS := by
    unfold ratLo scaleS
    rw [Nat.shiftLeft_eq]
    exact Nat.div_mul_le_self _ d
  exact_mod_cast h1

theorem le_ratHi (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ (ratHi n d : ℝ) / (scaleS : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_div_iff₀ hdR scaleS_pos]
  have h1 : n * scaleS ≤ ratHi n d * d := by
    unfold ratHi scaleS
    rw [Nat.shiftLeft_eq]
    have hmod := Nat.div_add_mod (n * 2 ^ 48 + (d - 1)) d
    have hlt := Nat.mod_lt (n * 2 ^ 48 + (d - 1)) hd
    have hle : n * 2 ^ 48 ≤ d * ((n * 2 ^ 48 + (d - 1)) / d) := by omega
    rw [mul_comm d] at hle
    exact hle
  exact_mod_cast h1

theorem mulLo_le (a b : ℕ) :
    (mulLo a b : ℝ) / (scaleS : ℝ) ≤ ((a : ℝ) / (scaleS : ℝ)) * ((b : ℝ) / (scaleS : ℝ)) := by
  rw [div_mul_div_comm, div_le_div_iff₀ scaleS_pos (mul_pos scaleS_pos scaleS_pos)]
  have h1 : mulLo a b * scaleS ≤ a * b := by
    unfold mulLo scaleS
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self (a * b) (2 ^ 48)
  have h2 : (mulLo a b : ℝ) * ((scaleS : ℝ) * (scaleS : ℝ)) =
      ((mulLo a b * scaleS : ℕ) : ℝ) * (scaleS : ℝ) := by push_cast; ring
  rw [h2]
  have h3 : ((mulLo a b * scaleS : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h3
  nlinarith [scaleS_pos]

theorem le_mulHi (a b : ℕ) :
    ((a : ℝ) / (scaleS : ℝ)) * ((b : ℝ) / (scaleS : ℝ)) ≤ (mulHi a b : ℝ) / (scaleS : ℝ) := by
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos scaleS_pos scaleS_pos) scaleS_pos]
  have h1 : a * b ≤ mulHi a b * scaleS := by
    unfold mulHi scaleS scaleSM1
    rw [Nat.shiftRight_eq_div_pow]
    have hmod := Nat.div_add_mod (281474976710655 + a * b) (2 ^ 48)
    have hlt := Nat.mod_lt (281474976710655 + a * b) (by positivity : 0 < 2 ^ 48)
    nlinarith
  have h2 : (mulHi a b : ℝ) * ((scaleS : ℝ) * (scaleS : ℝ)) =
      ((mulHi a b * scaleS : ℕ) : ℝ) * (scaleS : ℝ) := by push_cast; ring
  rw [h2]
  have h3 : ((a * b : ℕ) : ℝ) ≤ ((mulHi a b * scaleS : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h3
  nlinarith [scaleS_pos]

theorem divLo_le (a k : ℕ) (hk : 0 < k) :
    (divLo a k : ℝ) ≤ (a : ℝ) / ((k : ℝ) * (scaleS : ℝ)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [le_div_iff₀ (mul_pos hkR scaleS_pos)]
  have h1 : divLo a k * (k * scaleS) ≤ a := by
    unfold divLo scaleS
    have hs : (281474976710656 : ℕ) = 2 ^ 48 := rfl
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, hs, mul_comm k (2 ^ 48)]
    exact Nat.div_mul_le_self a (2 ^ 48 * k)
  exact_mod_cast h1

theorem le_divHi (a k : ℕ) (hk : 0 < k) :
    (a : ℝ) / ((k : ℝ) * (scaleS : ℝ)) ≤ (divHi a k : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [div_le_iff₀ (mul_pos hkR scaleS_pos)]
  have h1 : a ≤ divHi a k * (k * scaleS) := by
    unfold divHi scaleS scaleSM1
    have hs : (281474976710656 : ℕ) = 2 ^ 48 := rfl
    rw [Nat.shiftRight_eq_div_pow, hs]
    set q := (281474976710655 + a) / 2 ^ 48
    have hq : a ≤ q * 2 ^ 48 := by
      have hmod := Nat.div_add_mod (281474976710655 + a) (2 ^ 48)
      have hlt := Nat.mod_lt (281474976710655 + a) (by decide : 0 < 2 ^ 48)
      dsimp only [q]
      omega
    have hr : q ≤ ((q + (k - 1)) / k) * k := by
      have hmod := Nat.div_add_mod (q + (k - 1)) k
      have hlt := Nat.mod_lt (q + (k - 1)) hk
      have hle : q ≤ k * ((q + (k - 1)) / k) := by omega
      rwa [mul_comm] at hle
    calc a ≤ q * 2 ^ 48 := hq
      _ ≤ (((q + (k - 1)) / k) * k) * 2 ^ 48 := Nat.mul_le_mul_right _ hr
      _ = ((q + (k - 1)) / k) * (k * 2 ^ 48) := by ring
  exact_mod_cast h1

theorem nat_sub_le_of_nonneg {a b : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : (a : ℝ) - (b : ℝ) ≤ x) : ((a - b : ℕ) : ℝ) ≤ x := by
  by_cases hab : b ≤ a
  · rw [Nat.cast_sub hab]; exact h
  · have h0 : a - b = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hab)
    rw [h0, Nat.cast_zero]; exact hx

theorem le_nat_sub_cast {a b : ℕ} {x : ℝ} (h : x ≤ (a : ℝ) - (b : ℝ)) :
    x ≤ ((a - b : ℕ) : ℝ) := by
  by_cases hab : b ≤ a
  · rw [Nat.cast_sub hab]; exact h
  · have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr (lt_of_not_ge hab)
    have h0 : a - b = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hab)
    rw [h0, Nat.cast_zero]; linarith


noncomputable def cL : ℝ := 5 * Real.pi / 12
noncomputable def V1 : ℝ := 4 * Real.pi / 3
noncomputable def v4R : ℝ := (vol3DNum : ℝ) / (vol3DDen : ℝ)

theorem piLo_le_pi : (piLo : ℝ) / (scaleS : ℝ) ≤ Real.pi := by
  have hpi := Real.pi_gt_d20
  have hnum : (piLo : ℝ) / (scaleS : ℝ) ≤ 3.14159265358979323846 := by
    unfold piLo scaleS; norm_num
  linarith

theorem pi_le_piHi : Real.pi ≤ (piHi : ℝ) / (scaleS : ℝ) := by
  have hpi := Real.pi_lt_d20
  have hnum : 3.14159265358979323847 ≤ (piHi : ℝ) / (scaleS : ℝ) := by
    unfold piHi scaleS; norm_num
  linarith

theorem cLLo_le : (cLLo : ℝ) / (scaleS : ℝ) ≤ cL := by
  unfold cLLo cL
  calc (mulLo piLo (ratLo 5 12) : ℝ) / scaleS
      ≤ ((piLo : ℝ) / scaleS) * ((ratLo 5 12 : ℝ) / scaleS) := mulLo_le _ _
    _ ≤ Real.pi * ((5 : ℝ) / 12) := by
        apply mul_le_mul piLo_le_pi (by simpa using ratLo_le 5 12 (by decide))
        · positivity
        · exact le_of_lt Real.pi_pos
    _ = 5 * Real.pi / 12 := by ring

theorem le_cLHi : cL ≤ (cLHi : ℝ) / (scaleS : ℝ) := by
  unfold cLHi cL
  calc 5 * Real.pi / 12 = Real.pi * ((5 : ℝ) / 12) := by ring
    _ ≤ ((piHi : ℝ) / scaleS) * ((ratHi 5 12 : ℝ) / scaleS) := by
        apply mul_le_mul pi_le_piHi (by simpa using le_ratHi 5 12 (by decide))
        · norm_num
        · exact le_trans (le_of_lt Real.pi_pos) pi_le_piHi
    _ ≤ (mulHi piHi (ratHi 5 12) : ℝ) / scaleS := le_mulHi _ _

theorem v1Lo_le : (v1Lo : ℝ) / (scaleS : ℝ) ≤ V1 := by
  unfold v1Lo V1
  calc (mulLo piLo (ratLo 4 3) : ℝ) / scaleS
      ≤ ((piLo : ℝ) / scaleS) * ((ratLo 4 3 : ℝ) / scaleS) := mulLo_le _ _
    _ ≤ Real.pi * ((4 : ℝ) / 3) := by
        apply mul_le_mul piLo_le_pi (by simpa using ratLo_le 4 3 (by decide))
        · positivity
        · exact le_of_lt Real.pi_pos
    _ = 4 * Real.pi / 3 := by ring

theorem le_v1Hi : V1 ≤ (v1Hi : ℝ) / (scaleS : ℝ) := by
  unfold v1Hi V1
  calc 4 * Real.pi / 3 = Real.pi * ((4 : ℝ) / 3) := by ring
    _ ≤ ((piHi : ℝ) / scaleS) * ((ratHi 4 3 : ℝ) / scaleS) := by
        apply mul_le_mul pi_le_piHi (by simpa using le_ratHi 4 3 (by decide))
        · norm_num
        · exact le_trans (le_of_lt Real.pi_pos) pi_le_piHi
    _ ≤ (mulHi piHi (ratHi 4 3) : ℝ) / scaleS := le_mulHi _ _

theorem v4Lo_le : (v4Lo : ℝ) / (scaleS : ℝ) ≤ v4R := by
  unfold v4Lo v4R; exact ratLo_le vol3DNum vol3DDen (by unfold vol3DDen; decide)

noncomputable def V2 (t : ℝ) : ℝ := Real.pi * (4 / 3 + t - t ^ 3 / 12)

theorem le_v2Hi (tn td : ℕ) (htd : 0 < td) (ht : tn ≤ td) :
    V2 ((tn : ℝ) / (td : ℝ)) ≤ (v2Hi tn td : ℝ) / (scaleS : ℝ) := by
  unfold V2 v2Hi
  have htdR : (0 : ℝ) < (td : ℝ) := Nat.cast_pos.mpr htd
  have htR : (tn : ℝ) / (td : ℝ) ≤ 1 := (div_le_one htdR).mpr (Nat.cast_le.mpr ht)
  have hsub : tn * tn * tn ≤ 16 * (td * td * td) + 12 * tn * (td * td) := by
    have h1 : tn * tn * tn ≤ td * td * td := Nat.mul_le_mul (Nat.mul_le_mul ht ht) ht
    omega
  have hrat : 4 / 3 + (tn : ℝ) / (td : ℝ) - ((tn : ℝ) / (td : ℝ)) ^ 3 / 12 =
      ((16 * (td * td * td) + 12 * tn * (td * td) - tn * tn * tn : ℕ) : ℝ) /
      ((12 * (td * td * td) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsub]
    push_cast
    field_simp [ne_of_gt htdR]
    ring
  rw [hrat]
  have hnn : 0 ≤ ((16 * (td * td * td) + 12 * tn * (td * td) - tn * tn * tn : ℕ) : ℝ) /
      ((12 * (td * td * td) : ℕ) : ℝ) := by positivity
  calc Real.pi * (((16 * (td * td * td) + 12 * tn * (td * td) - tn * tn * tn : ℕ) : ℝ) /
        ((12 * (td * td * td) : ℕ) : ℝ))
      ≤ ((piHi : ℝ) / scaleS) * ((ratHi (16 * (td * td * td) + 12 * tn * (td * td) - tn * tn * tn)
          (12 * (td * td * td)) : ℝ) / scaleS) := by
        apply mul_le_mul pi_le_piHi (le_ratHi _ _ (by positivity)) hnn
          (le_trans (le_of_lt Real.pi_pos) pi_le_piHi)
    _ ≤ (mulHi piHi (ratHi (16 * (td * td * td) + 12 * tn * (td * td) - tn * tn * tn)
          (12 * (td * td * td))) : ℝ) / scaleS := le_mulHi _ _


noncomputable def expNegRem (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) - ∑ j ∈ Finset.range k, (-t) ^ j / (j.factorial : ℝ)

theorem expNegRem_zero (t : ℝ) : expNegRem 0 t = Real.exp (-t) := by
  simp [expNegRem]

theorem expNegRem_succ_zero (k : ℕ) : expNegRem (k + 1) 0 = 0 := by
  unfold expNegRem
  rw [Finset.sum_range_succ']
  simp

theorem hasDerivAt_expNegRem (k : ℕ) (t : ℝ) :
    HasDerivAt (expNegRem (k + 1)) (-expNegRem k t) t := by
  induction k with
  | zero =>
    have hfun : expNegRem 1 = fun x => Real.exp (-x) - 1 := by
      ext x; simp [expNegRem]
    rw [hfun, expNegRem_zero]
    have h1 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    exact (h1.sub (hasDerivAt_const t (1 : ℝ))).congr_deriv (by ring)
  | succ m ih =>
    have hfun : expNegRem (m + 2) = fun x =>
        expNegRem (m + 1) x - (-x) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      ext x; unfold expNegRem; rw [Finset.sum_range_succ]; ring
    rw [hfun]
    have hterm : HasDerivAt (fun x => (-x) ^ (m + 1) / ((m + 1).factorial : ℝ))
        ((-1) * (-t) ^ m / (m.factorial : ℝ)) t := by
      have hp : HasDerivAt (fun x => (-x) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (-t) ^ m * (-1)) t :=
        ((hasDerivAt_neg t).pow (m + 1))
      have hdiv := hp.div_const (((m + 1).factorial : ℕ) : ℝ)
      exact hdiv.congr_deriv (by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        field_simp [hm1])
    have hsub := ih.sub hterm
    exact hsub.congr_deriv (by
      unfold expNegRem
      rw [Finset.sum_range_succ]
      ring)

theorem expNegRem_sign (k : ℕ) :
    ∀ t : ℝ, 0 ≤ t →
      (Even k → 0 ≤ expNegRem k t) ∧ (Odd k → expNegRem k t ≤ 0) := by
  induction k with
  | zero =>
    intro t _
    exact ⟨fun _ => by rw [expNegRem_zero]; exact le_of_lt (Real.exp_pos _),
      fun h => absurd h (by decide)⟩
  | succ m ih =>
    intro t ht
    have hdiff : ∀ x : ℝ, DifferentiableAt ℝ (expNegRem (m + 1)) x :=
      fun x => (hasDerivAt_expNegRem m x).differentiableAt
    have hderiv : ∀ x : ℝ, deriv (expNegRem (m + 1)) x = -expNegRem m x :=
      fun x => (hasDerivAt_expNegRem m x).deriv
    constructor
    · intro hev
      have hodd : Odd m := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
      have hmono : MonotoneOn (expNegRem (m + 1)) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun x _ => (hdiff x).continuousAt.continuousWithinAt
        · exact fun x _ => (hdiff x).differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          rw [hderiv x]
          linarith [(ih x (le_of_lt hx)).2 hodd]
      have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
      rwa [expNegRem_succ_zero] at h0
    · intro hodd
      have hev : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      have hanti : AntitoneOn (expNegRem (m + 1)) (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · exact fun x _ => (hdiff x).continuousAt.continuousWithinAt
        · exact fun x _ => (hdiff x).differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          rw [hderiv x]
          linarith [(ih x (le_of_lt hx)).1 hev]
      have h0 := hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
      rwa [expNegRem_succ_zero] at h0

theorem expNeg_ge_taylor9 {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 +
      t ^ 6 / 720 - t ^ 7 / 5040 + t ^ 8 / 40320 - t ^ 9 / 362880 ≤ Real.exp (-t) := by
  have h := (expNegRem_sign 10 t ht).1 (by decide)
  unfold expNegRem at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

theorem expNeg_le_taylor10 {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 +
      t ^ 6 / 720 - t ^ 7 / 5040 + t ^ 8 / 40320 - t ^ 9 / 362880 + t ^ 10 / 3628800 := by
  have h := (expNegRem_sign 11 t ht).2 (by decide)
  unfold expNegRem at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma taylor_step_lo {p y k : ℕ} {v : ℝ} (hk : 0 < k)
    (hp : (p : ℝ) / (scaleS : ℝ) ≤ v) :
    (divLo (p * y) k : ℝ) / (scaleS : ℝ) ≤ v * ((y : ℝ) / (scaleS : ℝ)) / (k : ℝ) := by
  have h1 : (divLo (p * y) k : ℝ) ≤ ((p * y : ℕ) : ℝ) / ((k : ℝ) * scaleS) :=
    divLo_le (p * y) k hk
  have h2 : (divLo (p * y) k : ℝ) / scaleS ≤ ((p : ℝ) / scaleS) * ((y : ℝ) / scaleS) / (k : ℝ) := by
    rw [div_le_iff₀ scaleS_pos]
    calc (divLo (p * y) k : ℝ) ≤ ((p * y : ℕ) : ℝ) / ((k : ℝ) * scaleS) := h1
      _ = ((p : ℝ) / scaleS) * ((y : ℝ) / scaleS) / (k : ℝ) * scaleS := by
          push_cast; field_simp [scaleS_ne, (Nat.cast_pos.mpr hk).ne']
  have hnn : 0 ≤ (y : ℝ) / scaleS := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact le_trans h2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp hnn) (le_of_lt hkpos))

private lemma taylor_step_hi {p y k : ℕ} {v : ℝ} (hk : 0 < k)
    (hp : v ≤ (p : ℝ) / (scaleS : ℝ)) :
    v * ((y : ℝ) / (scaleS : ℝ)) / (k : ℝ) ≤ (divHi (p * y) k : ℝ) / (scaleS : ℝ) := by
  have h1 : ((p * y : ℕ) : ℝ) / ((k : ℝ) * scaleS) ≤ (divHi (p * y) k : ℝ) :=
    le_divHi (p * y) k hk
  have h2 : ((p : ℝ) / scaleS) * ((y : ℝ) / scaleS) / (k : ℝ) ≤ (divHi (p * y) k : ℝ) / scaleS := by
    rw [le_div_iff₀ scaleS_pos]
    calc ((p : ℝ) / scaleS) * ((y : ℝ) / scaleS) / (k : ℝ) * scaleS
        = ((p * y : ℕ) : ℝ) / ((k : ℝ) * scaleS) := by
          push_cast; field_simp [scaleS_ne, (Nat.cast_pos.mpr hk).ne']
      _ ≤ (divHi (p * y) k : ℝ) := h1
  have hnn : 0 ≤ (y : ℝ) / scaleS := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp hnn) (le_of_lt hkpos)) h2

theorem expNegSmallLo_le (y : ℕ) :
    (expNegSmallLo y : ℝ) / (scaleS : ℝ) ≤ Real.exp (-((y : ℝ) / (scaleS : ℝ))) := by
  set t : ℝ := (y : ℝ) / (scaleS : ℝ)
  have ht : 0 ≤ t := by positivity
  have h0l : (scaleS : ℝ) / scaleS ≤ 1 := by rw [div_self scaleS_ne]
  have h0h : (1 : ℝ) ≤ (scaleS : ℝ) / scaleS := by rw [div_self scaleS_ne]
  unfold expNegSmallLo
  dsimp only
  set pLo1 := divLo (scaleS * y) 1; set pHi1 := divHi (scaleS * y) 1
  set pLo2 := divLo (pLo1 * y) 2;   set pHi2 := divHi (pHi1 * y) 2
  set pLo3 := divLo (pLo2 * y) 3;   set pHi3 := divHi (pHi2 * y) 3
  set pLo4 := divLo (pLo3 * y) 4;   set pHi4 := divHi (pHi3 * y) 4
  set pLo5 := divLo (pLo4 * y) 5;   set pHi5 := divHi (pHi4 * y) 5
  set pLo6 := divLo (pLo5 * y) 6;   set pHi6 := divHi (pHi5 * y) 6
  set pLo7 := divLo (pLo6 * y) 7;   set pHi7 := divHi (pHi6 * y) 7
  set pLo8 := divLo (pLo7 * y) 8;   set pHi8 := divHi (pHi7 * y) 8
  set pHi9 := divHi (pHi8 * y) 9
  have hl1 : (pLo1 : ℝ) / scaleS ≤ t := by simpa [t] using taylor_step_lo (y := y) (by decide : 0 < 1) h0l
  have hh1 : t ≤ (pHi1 : ℝ) / scaleS := by simpa [t] using taylor_step_hi (y := y) (by decide : 0 < 1) h0h
  have hl2 : (pLo2 : ℝ) / scaleS ≤ t ^ 2 / 2 := by
    have := taylor_step_lo (y := y) (by decide : 0 < 2) hl1; simpa [t, pow_two] using this
  have hh2 : t ^ 2 / 2 ≤ (pHi2 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 2) hh1; simpa [t, pow_two] using this
  have hl3 : (pLo3 : ℝ) / scaleS ≤ t ^ 3 / 6 := by
    have := taylor_step_lo (y := y) (by decide : 0 < 3) hl2; convert this using 1; ring
  have hh3 : t ^ 3 / 6 ≤ (pHi3 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 3) hh2; convert this using 1; ring
  have hl4 : (pLo4 : ℝ) / scaleS ≤ t ^ 4 / 24 := by
    have := taylor_step_lo (y := y) (by decide : 0 < 4) hl3; convert this using 1; ring
  have hh4 : t ^ 4 / 24 ≤ (pHi4 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 4) hh3; convert this using 1; ring
  have hl5 : (pLo5 : ℝ) / scaleS ≤ t ^ 5 / 120 := by
    have := taylor_step_lo (y := y) (by decide : 0 < 5) hl4; convert this using 1; ring
  have hh5 : t ^ 5 / 120 ≤ (pHi5 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 5) hh4; convert this using 1; ring
  have hl6 : (pLo6 : ℝ) / scaleS ≤ t ^ 6 / 720 := by
    have := taylor_step_lo (y := y) (by decide : 0 < 6) hl5; convert this using 1; ring
  have hh6 : t ^ 6 / 720 ≤ (pHi6 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 6) hh5; convert this using 1; ring
  have hl7 : (pLo7 : ℝ) / scaleS ≤ t ^ 7 / 5040 := by
    have := taylor_step_lo (y := y) (by decide : 0 < 7) hl6; convert this using 1; ring
  have hh7 : t ^ 7 / 5040 ≤ (pHi7 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 7) hh6; convert this using 1; ring
  have hl8 : (pLo8 : ℝ) / scaleS ≤ t ^ 8 / 40320 := by
    have := taylor_step_lo (y := y) (by decide : 0 < 8) hl7; convert this using 1; ring
  have hh8 : t ^ 8 / 40320 ≤ (pHi8 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 8) hh7; convert this using 1; ring
  have hh9 : t ^ 9 / 362880 ≤ (pHi9 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 9) hh8; convert this using 1; ring
  rw [div_le_iff₀ scaleS_pos]
  apply nat_sub_le_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt scaleS_pos))
  have htay := expNeg_ge_taylor9 ht
  have hdiv : ((scaleS + pLo2 + pLo4 + pLo6 + pLo8 : ℕ) : ℝ) / scaleS -
      ((pHi1 + pHi3 + pHi5 + pHi7 + pHi9 : ℕ) : ℝ) / scaleS ≤ Real.exp (-t) := by
    push_cast
    have : ((scaleS : ℝ) + pLo2 + pLo4 + pLo6 + pLo8) / scaleS -
        ((pHi1 : ℝ) + pHi3 + pHi5 + pHi7 + pHi9) / scaleS =
        1 + pLo2 / scaleS + pLo4 / scaleS + pLo6 / scaleS + pLo8 / scaleS -
        pHi1 / scaleS - pHi3 / scaleS - pHi5 / scaleS - pHi7 / scaleS - pHi9 / scaleS := by
      rw [add_div, add_div, add_div, add_div, add_div, add_div, add_div, add_div, div_self scaleS_ne]; ring
    linarith
  have := mul_le_mul_of_nonneg_right hdiv (le_of_lt scaleS_pos)
  rw [sub_mul, div_mul_cancel₀ _ scaleS_ne, div_mul_cancel₀ _ scaleS_ne] at this
  exact this

theorem le_expNegSmallHi (y : ℕ) :
    Real.exp (-((y : ℝ) / (scaleS : ℝ))) ≤ (expNegSmallHi y : ℝ) / (scaleS : ℝ) := by
  set t : ℝ := (y : ℝ) / (scaleS : ℝ)
  have ht : 0 ≤ t := by positivity
  have h0l : (scaleS : ℝ) / scaleS ≤ 1 := by rw [div_self scaleS_ne]
  have h0h : (1 : ℝ) ≤ (scaleS : ℝ) / scaleS := by rw [div_self scaleS_ne]
  unfold expNegSmallHi
  dsimp only
  set pLo1 := divLo (scaleS * y) 1; set pHi1 := divHi (scaleS * y) 1
  set pLo2 := divLo (pLo1 * y) 2;   set pHi2 := divHi (pHi1 * y) 2
  set pLo3 := divLo (pLo2 * y) 3;   set pHi3 := divHi (pHi2 * y) 3
  set pLo4 := divLo (pLo3 * y) 4;   set pHi4 := divHi (pHi3 * y) 4
  set pLo5 := divLo (pLo4 * y) 5;   set pHi5 := divHi (pHi4 * y) 5
  set pLo6 := divLo (pLo5 * y) 6;   set pHi6 := divHi (pHi5 * y) 6
  set pLo7 := divLo (pLo6 * y) 7;   set pHi7 := divHi (pHi6 * y) 7
  set pLo8 := divLo (pLo7 * y) 8;   set pHi8 := divHi (pHi7 * y) 8
  set pLo9 := divLo (pLo8 * y) 9;   set pHi9 := divHi (pHi8 * y) 9
  set pHi10 := divHi (pHi9 * y) 10
  have hl1 : (pLo1 : ℝ) / scaleS ≤ t := by simpa [t] using taylor_step_lo (y := y) (by decide : 0 < 1) h0l
  have hh1 : t ≤ (pHi1 : ℝ) / scaleS := by simpa [t] using taylor_step_hi (y := y) (by decide : 0 < 1) h0h
  have hl2 : (pLo2 : ℝ) / scaleS ≤ t ^ 2 / 2 := by
    have := taylor_step_lo (y := y) (by decide : 0 < 2) hl1; simpa [t, pow_two] using this
  have hh2 : t ^ 2 / 2 ≤ (pHi2 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 2) hh1; simpa [t, pow_two] using this
  have hl3 : (pLo3 : ℝ) / scaleS ≤ t ^ 3 / 6 := by
    have := taylor_step_lo (y := y) (by decide : 0 < 3) hl2; convert this using 1; ring
  have hh3 : t ^ 3 / 6 ≤ (pHi3 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 3) hh2; convert this using 1; ring
  have hl4 : (pLo4 : ℝ) / scaleS ≤ t ^ 4 / 24 := by
    have := taylor_step_lo (y := y) (by decide : 0 < 4) hl3; convert this using 1; ring
  have hh4 : t ^ 4 / 24 ≤ (pHi4 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 4) hh3; convert this using 1; ring
  have hl5 : (pLo5 : ℝ) / scaleS ≤ t ^ 5 / 120 := by
    have := taylor_step_lo (y := y) (by decide : 0 < 5) hl4; convert this using 1; ring
  have hh5 : t ^ 5 / 120 ≤ (pHi5 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 5) hh4; convert this using 1; ring
  have hl6 : (pLo6 : ℝ) / scaleS ≤ t ^ 6 / 720 := by
    have := taylor_step_lo (y := y) (by decide : 0 < 6) hl5; convert this using 1; ring
  have hh6 : t ^ 6 / 720 ≤ (pHi6 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 6) hh5; convert this using 1; ring
  have hl7 : (pLo7 : ℝ) / scaleS ≤ t ^ 7 / 5040 := by
    have := taylor_step_lo (y := y) (by decide : 0 < 7) hl6; convert this using 1; ring
  have hh7 : t ^ 7 / 5040 ≤ (pHi7 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 7) hh6; convert this using 1; ring
  have hl8 : (pLo8 : ℝ) / scaleS ≤ t ^ 8 / 40320 := by
    have := taylor_step_lo (y := y) (by decide : 0 < 8) hl7; convert this using 1; ring
  have hh8 : t ^ 8 / 40320 ≤ (pHi8 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 8) hh7; convert this using 1; ring
  have hl9 : (pLo9 : ℝ) / scaleS ≤ t ^ 9 / 362880 := by
    have := taylor_step_lo (y := y) (by decide : 0 < 9) hl8; convert this using 1; ring
  have hh9 : t ^ 9 / 362880 ≤ (pHi9 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 9) hh8; convert this using 1; ring
  have hh10 : t ^ 10 / 3628800 ≤ (pHi10 : ℝ) / scaleS := by
    have := taylor_step_hi (y := y) (by decide : 0 < 10) hh9; convert this using 1; ring
  rw [le_div_iff₀ scaleS_pos]
  apply le_nat_sub_cast
  have htay := expNeg_le_taylor10 ht
  have hdiv : Real.exp (-t) ≤ ((scaleS + pHi2 + pHi4 + pHi6 + pHi8 + pHi10 : ℕ) : ℝ) / scaleS -
      ((pLo1 + pLo3 + pLo5 + pLo7 + pLo9 : ℕ) : ℝ) / scaleS := by
    push_cast
    have : ((scaleS : ℝ) + pHi2 + pHi4 + pHi6 + pHi8 + pHi10) / scaleS -
        ((pLo1 : ℝ) + pLo3 + pLo5 + pLo7 + pLo9) / scaleS =
        1 + pHi2 / scaleS + pHi4 / scaleS + pHi6 / scaleS + pHi8 / scaleS + pHi10 / scaleS -
        pLo1 / scaleS - pLo3 / scaleS - pLo5 / scaleS - pLo7 / scaleS - pLo9 / scaleS := by
      rw [add_div, add_div, add_div, add_div, add_div, add_div, add_div, add_div, add_div, div_self scaleS_ne]; ring
    linarith
  have := mul_le_mul_of_nonneg_right hdiv (le_of_lt scaleS_pos)
  rw [sub_mul, div_mul_cancel₀ _ scaleS_ne, div_mul_cancel₀ _ scaleS_ne] at this
  exact this

theorem expNegLoAux_le : ∀ (fuel x : ℕ),
    (expNegLoAux fuel x : ℝ) / (scaleS : ℝ) ≤ Real.exp (-((x : ℝ) / (scaleS : ℝ)))
  | 0, x => expNegSmallLo_le x
  | fuel + 1, x => by
    unfold expNegLoAux
    split_ifs with h
    · exact expNegSmallLo_le x
    · set x' := (x + 1) >>> 1
      have hx' : (x : ℝ) ≤ 2 * (x' : ℝ) := by
        have hnat : x ≤ 2 * ((x + 1) / 2) := by omega
        have hx'eq : x' = (x + 1) / 2 := by simp [x', Nat.shiftRight_eq_div_pow]
        rw [hx'eq]; exact_mod_cast hnat
      have hih := expNegLoAux_le fuel x'
      cases he : expNegLoAux fuel x' with
      | zero => simp only [Nat.cast_zero, zero_div]; exact le_of_lt (Real.exp_pos _)
      | succ e =>
        rw [he] at hih
        dsimp only
        calc ((((e + 1) * (e + 1)) >>> 48 : ℕ) : ℝ) / scaleS
            = (mulLo (e + 1) (e + 1) : ℝ) / scaleS := rfl
          _ ≤ (((e + 1 : ℕ) : ℝ) / scaleS) * (((e + 1 : ℕ) : ℝ) / scaleS) := mulLo_le _ _
          _ ≤ Real.exp (-((x' : ℝ) / scaleS)) * Real.exp (-((x' : ℝ) / scaleS)) :=
              mul_le_mul hih hih (by positivity) (le_of_lt (Real.exp_pos _))
          _ = Real.exp (-(2 * ((x' : ℝ) / scaleS))) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-((x : ℝ) / scaleS)) := by
              apply Real.exp_le_exp.mpr
              have : (x : ℝ) / scaleS ≤ 2 * ((x' : ℝ) / scaleS) := by
                rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hx' (le_of_lt scaleS_pos)
              linarith

theorem expNegLo_le (x : ℕ) :
    (expNegLo x : ℝ) / (scaleS : ℝ) ≤ Real.exp (-((x : ℝ) / (scaleS : ℝ))) := by
  unfold expNegLo
  split_ifs
  · simp only [Nat.cast_zero, zero_div]; exact le_of_lt (Real.exp_pos _)
  · exact expNegLoAux_le 5 x

theorem le_expNegHiAux : ∀ (fuel x : ℕ),
    Real.exp (-((x : ℝ) / (scaleS : ℝ))) ≤ (expNegHiAux fuel x : ℝ) / (scaleS : ℝ)
  | 0, x => le_expNegSmallHi x
  | fuel + 1, x => by
    unfold expNegHiAux
    split_ifs with h
    · exact le_expNegSmallHi x
    · set x' := x >>> 1
      have hx' : 2 * (x' : ℝ) ≤ (x : ℝ) := by
        have hnat : 2 * (x / 2) ≤ x := by omega
        have hx'eq : x' = x / 2 := by simp [x', Nat.shiftRight_eq_div_pow]
        rw [hx'eq]; exact_mod_cast hnat
      have hih := le_expNegHiAux fuel x'
      cases he : expNegHiAux fuel x' with
      | zero =>
        rw [he, Nat.cast_zero, zero_div] at hih
        exact absurd hih (not_le.mpr (Real.exp_pos _))
      | succ e =>
        rw [he] at hih
        dsimp only
        calc Real.exp (-((x : ℝ) / scaleS))
            ≤ Real.exp (-(2 * ((x' : ℝ) / scaleS))) := by
              apply Real.exp_le_exp.mpr
              have : 2 * ((x' : ℝ) / scaleS) ≤ (x : ℝ) / scaleS := by
                rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hx' (le_of_lt scaleS_pos)
              linarith
          _ = Real.exp (-((x' : ℝ) / scaleS)) * Real.exp (-((x' : ℝ) / scaleS)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ (((e + 1 : ℕ) : ℝ) / scaleS) * (((e + 1 : ℕ) : ℝ) / scaleS) :=
              mul_le_mul hih hih (le_of_lt (Real.exp_pos _)) (by positivity)
          _ ≤ (mulHi (e + 1) (e + 1) : ℝ) / scaleS := le_mulHi _ _
          _ = (((scaleSM1 + (e + 1) * (e + 1)) >>> 48 : ℕ) : ℝ) / scaleS := rfl

theorem le_expNegHi (x : ℕ) :
    Real.exp (-((x : ℝ) / (scaleS : ℝ))) ≤ (expNegHi x : ℝ) / (scaleS : ℝ) :=
  le_expNegHiAux 5 x


theorem sumSpan_eq_finset_sum (val : ℕ → ℕ) :
    ∀ (count lo : ℕ), sumSpan val lo count = ∑ i ∈ Finset.range count, val (lo + i)
  | 0, _ => by simp [sumSpan]
  | count + 1, lo => by
    rw [sumSpan, sumSpan_eq_finset_sum val count (lo + 1), Finset.sum_range_succ']
    simp [Nat.add_comm, Nat.add_left_comm]

theorem trapezoid_le_integral_of_concaveOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hconc : ConcaveOn ℝ (Set.Icc a b) f) :
    (b - a) * ((f a + f b) / 2) ≤ ∫ x in a..b, f x := by
  by_cases heq : a = b
  · subst heq; simp
  have hlt : a < b := lt_of_le_of_ne hab heq
  have hba : 0 < b - a := sub_pos.mpr hlt
  let g : ℝ → ℝ := fun x => ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b
  have hle : ∀ x ∈ Set.Icc a b, g x ≤ f x := by
    intro x hx
    have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) (le_of_lt hba)
    have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hba)
    have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp [ne_of_gt hba]; ring
    have hxcomb : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
      simp only [smul_eq_mul]; field_simp [ne_of_gt hba]; ring
    have h := hconc.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) h1 h2 hsum
    simp only [smul_eq_mul] at hxcomb h
    rw [hxcomb] at h
    exact h
  have hgi : IntervalIntegrable g volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have hfi : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab
  have hint_g : ∫ x in a..b, g x = (b - a) * ((f a + f b) / 2) := by
    have hF : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t => (-(b - t) ^ 2 / (2 * (b - a))) * f a +
          ((t - a) ^ 2 / (2 * (b - a))) * f b) (g x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t => -(b - t) ^ 2 / (2 * (b - a))) ((b - x) / (b - a)) x :=
        ((((hasDerivAt_id x).const_sub b).pow 2).neg.div_const (2 * (b - a))).congr_deriv
          (by simp only [Nat.cast_ofNat, id_eq]; field_simp [ne_of_gt hba]; ring)
      have hd2 : HasDerivAt (fun t => (t - a) ^ 2 / (2 * (b - a))) ((x - a) / (b - a)) x :=
        ((((hasDerivAt_id x).sub_const a).pow 2).div_const (2 * (b - a))).congr_deriv
          (by simp only [Nat.cast_ofNat, id_eq]; field_simp [ne_of_gt hba]; ring)
      exact (hd1.mul_const (f a)).add (hd2.mul_const (f b))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hgi]
    field_simp [ne_of_gt hba]; ring
  rw [← hint_g]
  exact intervalIntegral.integral_mono_on hab hgi hfi hle

theorem right_rect_le_integral_of_antitoneOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hanti : AntitoneOn f (Set.Icc a b)) :
    (b - a) * f b ≤ ∫ x in a..b, f x := by
  have h1 : ∫ _ in a..b, f b = (b - a) * f b := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [← h1]
  exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (hcont.intervalIntegrable_of_Icc hab) (fun x hx => hanti hx (right_mem_Icc.mpr hab) hx.2)

theorem midpoint_le_integral_of_convexOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hconv : ConvexOn ℝ (Set.Icc a b) f) :
    (b - a) * f ((a + b) / 2) ≤ ∫ x in a..b, f x := by
  have hfi : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab
  have hfi_rev : IntervalIntegrable (fun x => f (a + b - x)) volume a b := by
    have hcont' : ContinuousOn (fun x => f (a + b - x)) (Set.Icc a b) :=
      hcont.comp (continuous_const.sub continuous_id).continuousOn
        (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    exact hcont'.intervalIntegrable_of_Icc hab
  have hpw : ∀ x ∈ Set.Icc a b, f ((a + b) / 2) ≤ (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f (a + b - x) := by
    intro x hx
    have hx' : a + b - x ∈ Set.Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h := hconv.2 hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * (a + b - x) = (a + b) / 2 := by ring
    simp only [smul_eq_mul] at h
    rwa [hmid] at h
  have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    ((hfi.const_mul (1 / 2)).add (hfi_rev.const_mul (1 / 2))) hpw
  rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add (hfi.const_mul _) (hfi_rev.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hrev : ∫ x in a..b, f (a + b - x) = ∫ x in a..b, f x := by
    have hcs := intervalIntegral.integral_comp_sub_left f (a + b) (a := a) (b := b)
    rw [add_sub_cancel_right, add_sub_cancel_left] at hcs
    exact hcs
  rw [hrev] at hmono
  linarith

theorem integral_split_uniform {f : ℝ → ℝ} (a h : ℝ) (N : ℕ)
    (hf : ∀ i < N, IntervalIntegrable f volume (a + i * h) (a + (i + 1) * h)) :
    ∑ i ∈ Finset.range N, ∫ x in (a + i * h)..(a + (i + 1) * h), f x =
      ∫ x in a..(a + N * h), f x := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))]
    have h1 : ∀ r ≤ m, IntervalIntegrable f volume a (a + r * h) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        have hstep := hf k (by omega)
        have hprev := ihk (by omega)
        simpa [Nat.cast_succ, add_mul, one_mul, add_assoc] using hprev.trans hstep
    have h2 := hf m (Nat.lt_succ_self m)
    simpa [Nat.cast_succ, add_mul, one_mul, add_assoc] using
      intervalIntegral.integral_add_adjacent_intervals (h1 m le_rfl) h2


noncomputable def f1b (r : ℝ) : ℝ := (8 / 5 : ℝ) * Real.exp (-cL * r ^ 3) - 3 / 5

theorem f1b_deriv1 (r : ℝ) :
    HasDerivAt f1b (-(24 / 5 : ℝ) * cL * r ^ 2 * Real.exp (-cL * r ^ 3)) r := by
  have h1 : HasDerivAt (fun x : ℝ => -cL * x ^ 3) (-cL * (3 * r ^ 2)) r := by
    simpa using ((hasDerivAt_pow 3 r).const_mul (-cL))
  have h2 := (h1.exp.const_mul (8 / 5 : ℝ)).sub_const (3 / 5 : ℝ)
  exact h2.congr_deriv (by ring)

theorem f1b_deriv2 (r : ℝ) :
    HasDerivAt (deriv f1b)
      ((24 / 5 : ℝ) * cL * r * (3 * cL * r ^ 3 - 2) * Real.exp (-cL * r ^ 3)) r := by
  have hdeq : deriv f1b = fun x => -(24 / 5 : ℝ) * cL * x ^ 2 * Real.exp (-cL * x ^ 3) := by
    ext x; exact (f1b_deriv1 x).deriv
  rw [hdeq]
  have h1 : HasDerivAt (fun x : ℝ => -(24 / 5 : ℝ) * cL * x ^ 2)
      (-(24 / 5 : ℝ) * cL * (2 * r)) r := by
    simpa using ((hasDerivAt_pow 2 r).const_mul (-(24 / 5 : ℝ) * cL))
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-cL * x ^ 3))
      (Real.exp (-cL * r ^ 3) * (-cL * (3 * r ^ 2))) r :=
    (((hasDerivAt_pow 3 r).const_mul (-cL)).exp)
  exact (h1.mul h2).congr_deriv (by ring)

theorem side_cond_concave_real : 3 * cL * ((39 : ℝ) / 50) ^ 3 < 2 := by
  have h := side_cond_concave
  have hR : ((mulHi (3 * cLHi) (ratHi (rcN * rcN * rcN) (rcD * rcD * rcD)) : ℕ) : ℝ) / scaleS < 2 := by
    rw [div_lt_iff₀ scaleS_pos]
    have : ((mulHi (3 * cLHi) (ratHi (rcN * rcN * rcN) (rcD * rcD * rcD)) : ℕ) : ℝ) <
        ((2 * scaleS : ℕ) : ℝ) := Nat.cast_lt.mpr h
    push_cast at this; linarith
  have h1 : 3 * cL ≤ ((3 * cLHi : ℕ) : ℝ) / scaleS := by
    push_cast; rw [mul_div_assoc]; linarith [le_cLHi]
  have h2 : ((39 : ℝ) / 50) ^ 3 ≤ ((ratHi (rcN * rcN * rcN) (rcD * rcD * rcD) : ℕ) : ℝ) / scaleS := by
    have hrat := le_ratHi (rcN * rcN * rcN) (rcD * rcD * rcD) (by unfold rcD; decide)
    have heq : ((39 : ℝ) / 50) ^ 3 = ((rcN * rcN * rcN : ℕ) : ℝ) / ((rcD * rcD * rcD : ℕ) : ℝ) := by
      unfold rcN rcD; push_cast; ring
    rw [heq]; exact hrat
  have h3 : 3 * cL * ((39 : ℝ) / 50) ^ 3 ≤
      (((3 * cLHi : ℕ) : ℝ) / scaleS) * (((ratHi (rcN * rcN * rcN) (rcD * rcD * rcD) : ℕ) : ℝ) / scaleS) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  exact lt_of_le_of_lt (le_trans h3 (le_mulHi _ _)) hR

theorem side_cond_convex_real : 2 < 3 * cL * ((4 : ℝ) / 5) ^ 3 := by
  have h := side_cond_convex
  have hR : 2 < ((mulLo (3 * cLLo) (ratLo (rvN * rvN * rvN) (rvD * rvD * rvD)) : ℕ) : ℝ) / scaleS := by
    rw [lt_div_iff₀ scaleS_pos]
    have : ((2 * scaleS : ℕ) : ℝ) <
        ((mulLo (3 * cLLo) (ratLo (rvN * rvN * rvN) (rvD * rvD * rvD)) : ℕ) : ℝ) := Nat.cast_lt.mpr h
    push_cast at this; linarith
  have h1 : ((3 * cLLo : ℕ) : ℝ) / scaleS ≤ 3 * cL := by
    push_cast; rw [mul_div_assoc]; linarith [cLLo_le]
  have h2 : ((ratLo (rvN * rvN * rvN) (rvD * rvD * rvD) : ℕ) : ℝ) / scaleS ≤ ((4 : ℝ) / 5) ^ 3 := by
    have hrat := ratLo_le (rvN * rvN * rvN) (rvD * rvD * rvD) (by unfold rvD; decide)
    have heq : ((rvN * rvN * rvN : ℕ) : ℝ) / ((rvD * rvD * rvD : ℕ) : ℝ) = ((4 : ℝ) / 5) ^ 3 := by
      unfold rvN rvD; push_cast; ring
    rwa [heq] at hrat
  have h3 : (((3 * cLLo : ℕ) : ℝ) / scaleS) * (((ratLo (rvN * rvN * rvN) (rvD * rvD * rvD) : ℕ) : ℝ) / scaleS) ≤
      3 * cL * ((4 : ℝ) / 5) ^ 3 :=
    mul_le_mul h1 h2 (by positivity) (by unfold cL; positivity [Real.pi_pos])
  exact lt_of_lt_of_le hR (le_trans (mulLo_le _ _) h3)

theorem side_cond_iso_r0_real : 2 < V1 * ((43 : ℝ) / 50) ^ 3 := by
  have h := side_cond_iso_r0
  have hR : 2 < ((mulLo v1Lo (ratLo (r0N * r0N * r0N) (r0D * r0D * r0D)) : ℕ) : ℝ) / scaleS := by
    rw [lt_div_iff₀ scaleS_pos]
    have : ((2 * scaleS : ℕ) : ℝ) <
        ((mulLo v1Lo (ratLo (r0N * r0N * r0N) (r0D * r0D * r0D)) : ℕ) : ℝ) := Nat.cast_lt.mpr h
    push_cast at this; linarith
  have h2 : ((ratLo (r0N * r0N * r0N) (r0D * r0D * r0D) : ℕ) : ℝ) / scaleS ≤ ((43 : ℝ) / 50) ^ 3 := by
    have := ratLo_le (r0N * r0N * r0N) (r0D * r0D * r0D) (by unfold r0D; decide)
    unfold r0N r0D at this ⊢
    convert this using 1; push_cast; ring
  have h3 : ((v1Lo : ℝ) / scaleS) * (((ratLo (r0N * r0N * r0N) (r0D * r0D * r0D) : ℕ) : ℝ) / scaleS) ≤
      V1 * ((43 : ℝ) / 50) ^ 3 :=
    mul_le_mul v1Lo_le h2 (by positivity) (by unfold V1; positivity [Real.pi_pos])
  exact lt_of_lt_of_le hR (le_trans (mulLo_le _ _) h3)

theorem f1b_concaveOn : ConcaveOn ℝ (Set.Icc 0 ((39 : ℝ) / 50)) f1b := by
  apply concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
  · exact fun x _ => (f1b_deriv1 x).differentiableAt.differentiableWithinAt
  · exact fun x _ => (f1b_deriv2 x).differentiableAt.differentiableWithinAt
  · intro x hx
    change deriv (deriv f1b) x ≤ 0
    rw [(f1b_deriv2 x).deriv]
    have hcL : 0 < cL := by unfold cL; positivity [Real.pi_pos]
    have hpow : x ^ 3 ≤ ((39 : ℝ) / 50) ^ 3 := pow_le_pow_left₀ hx.1 hx.2 3
    have hneg : 3 * cL * x ^ 3 - 2 ≤ 0 := by nlinarith [side_cond_concave_real]
    have hpos : 0 ≤ (24 / 5 : ℝ) * cL * x * Real.exp (-cL * x ^ 3) := by
      have := hx.1; positivity [Real.exp_pos (-cL * x ^ 3)]
    nlinarith

theorem f1b_antitoneOn : AntitoneOn f1b (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact fun x _ => (f1b_deriv1 x).continuousAt.continuousWithinAt
  · exact fun x _ => (f1b_deriv1 x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(f1b_deriv1 x).deriv]
    have hcL : 0 < cL := by unfold cL; positivity [Real.pi_pos]
    have hxe : 0 ≤ x ^ 2 * Real.exp (-cL * x ^ 3) := by positivity
    nlinarith

theorem f1b_convexOn : ConvexOn ℝ (Set.Ici ((4 : ℝ) / 5)) f1b := by
  apply convexOn_of_deriv2_nonneg' (convex_Ici _)
  · exact fun x _ => (f1b_deriv1 x).differentiableAt.differentiableWithinAt
  · exact fun x _ => (f1b_deriv2 x).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv f1b) x
    rw [(f1b_deriv2 x).deriv]
    have hcL : 0 < cL := by unfold cL; positivity [Real.pi_pos]
    have hx0 : 0 ≤ x := le_trans (by norm_num) hx
    have hpow : ((4 : ℝ) / 5) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
    have hpos1 : 0 ≤ 3 * cL * x ^ 3 - 2 := by nlinarith [side_cond_convex_real]
    have hpos2 : 0 ≤ (24 / 5 : ℝ) * cL * x * Real.exp (-cL * x ^ 3) := by
      positivity [Real.exp_pos (-cL * x ^ 3)]
    nlinarith

theorem f1bLo_le (rn rd : ℕ) (hrd : 0 < rd) (hr : ((rn : ℝ) / rd) ≤ (43 : ℝ) / 50) :
    (f1bLo rn rd : ℝ) / (scaleS : ℝ) ≤ f1b ((rn : ℝ) / (rd : ℝ)) := by
  have h1 : cL * ((rn : ℝ) / rd) ^ 3 ≤
      ((mulHi cLHi (ratHi (rn * rn * rn) (rd * rd * rd)) : ℕ) : ℝ) / scaleS := by
    have hr3 : ((rn : ℝ) / rd) ^ 3 ≤ ((ratHi (rn * rn * rn) (rd * rd * rd) : ℕ) : ℝ) / scaleS := by
      have := le_ratHi (rn * rn * rn) (rd * rd * rd) (by positivity)
      convert this using 1; push_cast; ring
    have hcLpos : 0 ≤ cL := by unfold cL; positivity [Real.pi_pos]
    exact le_trans (mul_le_mul le_cLHi hr3 (by positivity) (le_trans hcLpos le_cLHi)) (le_mulHi _ _)
  have hex : (expNegLo (mulHi cLHi (ratHi (rn * rn * rn) (rd * rd * rd))) : ℝ) / scaleS ≤
      Real.exp (-cL * ((rn : ℝ) / rd) ^ 3) := by
    calc (expNegLo (mulHi cLHi (ratHi (rn * rn * rn) (rd * rd * rd))) : ℝ) / scaleS
        ≤ Real.exp (-(((mulHi cLHi (ratHi (rn * rn * rn) (rd * rd * rd)) : ℕ) : ℝ) / scaleS)) :=
          expNegLo_le _
      _ ≤ Real.exp (-cL * ((rn : ℝ) / rd) ^ 3) := by
          apply Real.exp_le_exp.mpr; linarith
  have hfnn : 0 ≤ f1b ((rn : ℝ) / rd) := by
    unfold f1b
    have hcl_lt : cL * ((rn : ℝ) / rd) ^ 3 < 0.9 := by
      have hpi := Real.pi_lt_d20
      have hc : cL < 1.31 := by unfold cL; linarith
      have hpow : ((rn : ℝ) / rd) ^ 3 ≤ ((43 : ℝ) / 50) ^ 3 := pow_le_pow_left₀ (by positivity) hr 3
      have hc0 : 0 ≤ cL := by unfold cL; positivity [Real.pi_pos]
      nlinarith
    have hex_gt : (3 / 8 : ℝ) < Real.exp (-cL * ((rn : ℝ) / rd) ^ 3) := by
      have h1 : Real.exp (-(0.9 : ℝ)) ≤ Real.exp (-cL * ((rn : ℝ) / rd) ^ 3) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 := expNeg_ge_taylor9 (by norm_num : (0 : ℝ) ≤ 0.9)
      norm_num at h2
      linarith
    linarith
  unfold f1bLo
  dsimp only
  rw [div_le_iff₀ scaleS_pos]
  apply nat_sub_le_of_nonneg (mul_nonneg hfnn (le_of_lt scaleS_pos))
  have h85 : (c85Lo : ℝ) / scaleS ≤ 8 / 5 := by unfold c85Lo; simpa using ratLo_le 8 5 (by decide)
  have h35 : 3 / 5 ≤ (c35Hi : ℝ) / scaleS := by unfold c35Hi; simpa using le_ratHi 3 5 (by decide)
  have hmul : (mulLo c85Lo (expNegLo (mulHi cLHi (ratHi (rn * rn * rn) (rd * rd * rd)))) : ℝ) / scaleS ≤
      (8 / 5 : ℝ) * Real.exp (-cL * ((rn : ℝ) / rd) ^ 3) := by
    calc _ ≤ ((c85Lo : ℝ) / scaleS) * ((expNegLo _ : ℝ) / scaleS) := mulLo_le _ _
      _ ≤ (8 / 5 : ℝ) * Real.exp (-cL * ((rn : ℝ) / rd) ^ 3) :=
          mul_le_mul h85 hex (by positivity) (by norm_num)
  have hsub : (mulLo c85Lo (expNegLo (mulHi cLHi (ratHi (rn * rn * rn) (rd * rd * rd)))) : ℝ) / scaleS -
      (c35Hi : ℝ) / scaleS ≤ f1b ((rn : ℝ) / rd) := by
    unfold f1b; linarith
  have := mul_le_mul_of_nonneg_right hsub (le_of_lt scaleS_pos)
  rw [sub_mul, div_mul_cancel₀ _ scaleS_ne, div_mul_cancel₀ _ scaleS_ne] at this
  exact this

theorem base_integral_lb :
    (baseTotalLo : ℝ) / (scaleS : ℝ) ≤ ∫ r in (0 : ℝ)..((43 : ℝ) / 50), f1b r := by
  have hcont : Continuous f1b := by unfold f1b; fun_prop
  have hseg1 : ((sumSpan base1Panel 0 K1 : ℕ) : ℝ) / scaleS ≤ ∫ r in (0 : ℝ)..((39 : ℝ) / 50), f1b r := by
    rw [sumSpan_eq_finset_sum, Nat.cast_sum, Finset.sum_div]
    let h1 : ℝ := (39 : ℝ) / (50 * K1)
    have hh1_pos : 0 < h1 := by dsimp only [h1]; unfold K1; norm_num
    have hsplit := integral_split_uniform (f := f1b) 0 h1 K1 (fun _ _ => hcont.intervalIntegrable _ _)
    have hend : (0 : ℝ) + (K1 : ℝ) * h1 = 39 / 50 := by dsimp only [h1]; unfold K1; norm_num
    rw [hend] at hsplit
    rw [← hsplit]
    apply Finset.sum_le_sum
    intro i hi
    have hi_lt : i < K1 := Finset.mem_range.mp hi
    set a := (0 : ℝ) + (i : ℝ) * h1
    set b := (0 : ℝ) + ((i + 1 : ℕ) : ℝ) * h1
    have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
    have ha_eq : a = ((i * rcN : ℕ) : ℝ) / ((rcD * K1 : ℕ) : ℝ) := by
      dsimp only [a, h1]; unfold rcN rcD K1; push_cast; ring
    have hb_eq : b = (((i + 1) * rcN : ℕ) : ℝ) / ((rcD * K1 : ℕ) : ℝ) := by
      dsimp only [b, h1]; unfold rcN rcD K1; push_cast; ring
    have hsub_icc : Set.Icc a b ⊆ Set.Icc 0 (39 / 50 : ℝ) := by
      intro x hx
      refine ⟨le_trans (by dsimp only [a]; positivity) hx.1, le_trans hx.2 ?_⟩
      dsimp only [b, h1]; unfold K1
      have : ((i + 1 : ℕ) : ℝ) ≤ 64 := by exact_mod_cast hi_lt
      nlinarith
    have htrap := trapezoid_le_integral_of_concaveOn hab hcont.continuousOn (f1b_concaveOn.subset hsub_icc (convex_Icc a b))
    have hba : b - a = h1 := by dsimp only [a, b]; push_cast; ring
    rw [hba] at htrap
    have hh1_le : (h1Lo : ℝ) / scaleS ≤ h1 := by
      unfold h1Lo rcN rcD K1; dsimp only [h1]
      have hr := ratLo_le 39 (50 * 64) (by decide)
      have heq : ((39 : ℕ) : ℝ) / ((50 * 64 : ℕ) : ℝ) = (39 : ℝ) / (50 * (64 : ℕ)) := by push_cast; ring
      rwa [heq] at hr
    have hfa : (f1bLo (i * rcN) (rcD * K1) : ℝ) / scaleS ≤ f1b a := by
      rw [ha_eq]
      apply f1bLo_le _ _ (by unfold rcD K1; decide)
      rw [← ha_eq]; linarith [(hsub_icc (left_mem_Icc.mpr hab)).2]
    have hfb : (f1bLo ((i + 1) * rcN) (rcD * K1) : ℝ) / scaleS ≤ f1b b := by
      rw [hb_eq]
      apply f1bLo_le _ _ (by unfold rcD K1; decide)
      rw [← hb_eq]; linarith [(hsub_icc (right_mem_Icc.mpr hab)).2]
    have havg : (((f1bLo (i * rcN) (rcD * K1) + f1bLo ((i + 1) * rcN) (rcD * K1)) >>> 1 : ℕ) : ℝ) / scaleS ≤
        (f1b a + f1b b) / 2 := by
      have hdiv2 : ((f1bLo (i * rcN) (rcD * K1) + f1bLo ((i + 1) * rcN) (rcD * K1)) >>> 1 : ℕ) * 2 ≤
          f1bLo (i * rcN) (rcD * K1) + f1bLo ((i + 1) * rcN) (rcD * K1) := by
        rw [Nat.shiftRight_eq_div_pow]; norm_num; exact Nat.div_mul_le_self _ 2
      have hdiv2R : (((f1bLo (i * rcN) (rcD * K1) + f1bLo ((i + 1) * rcN) (rcD * K1)) >>> 1 : ℕ) : ℝ) * 2 ≤
          (f1bLo (i * rcN) (rcD * K1) : ℝ) + (f1bLo ((i + 1) * rcN) (rcD * K1) : ℝ) := by exact_mod_cast hdiv2
      have hstep : (((f1bLo (i * rcN) (rcD * K1) + f1bLo ((i + 1) * rcN) (rcD * K1)) >>> 1 : ℕ) : ℝ) / scaleS ≤
          ((f1bLo (i * rcN) (rcD * K1) : ℝ) / scaleS + (f1bLo ((i + 1) * rcN) (rcD * K1) : ℝ) / scaleS) / 2 := by
        rw [← add_div, div_div, div_le_div_iff₀ scaleS_pos (mul_pos scaleS_pos (by norm_num : (0 : ℝ) < 2))]
        rw [mul_comm (scaleS : ℝ) 2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hdiv2R scaleS_pos.le
      linarith
    have hpan : (base1Panel (0 + i) : ℝ) / scaleS ≤ h1 * ((f1b a + f1b b) / 2) := by
      simp only [Nat.zero_add]; unfold base1Panel
      exact le_trans (mulLo_le _ _) (mul_le_mul hh1_le havg (by positivity) (le_of_lt hh1_pos))
    have hb_cast : (0 : ℝ) + ((i : ℝ) + 1) * h1 = b := by dsimp only [b]; push_cast; ring
    rw [hb_cast]
    exact le_trans hpan htrap
  have hseg2 : ((sumSpan base2Panel 0 K2 : ℕ) : ℝ) / scaleS ≤ ∫ r in ((39 : ℝ) / 50)..((4 : ℝ) / 5), f1b r := by
    rw [sumSpan_eq_finset_sum, Nat.cast_sum, Finset.sum_div]
    let h2 : ℝ := ((h2N : ℝ) / (h2D : ℝ))
    have hh2_pos : 0 < h2 := by dsimp only [h2]; unfold h2N h2D rvN rcD rcN rvD K2; norm_num
    have hsplit := integral_split_uniform (f := f1b) (39 / 50) h2 K2 (fun _ _ => hcont.intervalIntegrable _ _)
    have hend : (39 : ℝ) / 50 + (K2 : ℝ) * h2 = 4 / 5 := by
      dsimp only [h2]; unfold h2N h2D rvN rcD rcN rvD K2; norm_num
    rw [hend] at hsplit
    rw [← hsplit]
    apply Finset.sum_le_sum
    intro i hi
    have hi_lt : i < K2 := Finset.mem_range.mp hi
    set a := (39 : ℝ) / 50 + (i : ℝ) * h2
    set b := (39 : ℝ) / 50 + ((i + 1 : ℕ) : ℝ) * h2
    have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
    have hb_eq : b = ((rcN * rvD * K2 + (i + 1) * h2N : ℕ) : ℝ) / (h2D : ℝ) := by
      dsimp only [b, h2]; unfold h2N h2D rcN rcD rvN rvD K2; push_cast; ring
    have hsub_ici : Set.Icc a b ⊆ Set.Ici (0 : ℝ) := fun x hx => le_trans (by dsimp only [a]; positivity) hx.1
    have hrect := right_rect_le_integral_of_antitoneOn hab hcont.continuousOn (f1b_antitoneOn.mono hsub_ici)
    have hba : b - a = h2 := by dsimp only [a, b]; push_cast; ring
    rw [hba] at hrect
    have hh2_le : (h2Lo : ℝ) / scaleS ≤ h2 := ratLo_le h2N h2D (by unfold h2D rcD rvD K2; decide)
    have hfb : (f1bLo (rcN * rvD * K2 + (i + 1) * h2N) h2D : ℝ) / scaleS ≤ f1b b := by
      rw [hb_eq]
      apply f1bLo_le _ _ (by unfold h2D rcD rvD K2; decide)
      rw [← hb_eq]; dsimp only [b, h2]; unfold h2N h2D rcN rcD rvN rvD K2
      have : ((i + 1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast hi_lt
      nlinarith
    have hpan : (base2Panel (0 + i) : ℝ) / scaleS ≤ h2 * f1b b := by
      simp only [Nat.zero_add]; unfold base2Panel
      exact le_trans (mulLo_le _ _) (mul_le_mul hh2_le hfb (by positivity) (le_of_lt hh2_pos))
    have hb_cast : (39 : ℝ) / 50 + ((i : ℝ) + 1) * h2 = b := by dsimp only [b]; push_cast; ring
    rw [hb_cast]
    exact le_trans hpan hrect
  have hseg3 : ((sumSpan base3Panel 0 K3 : ℕ) : ℝ) / scaleS ≤ ∫ r in ((4 : ℝ) / 5)..((43 : ℝ) / 50), f1b r := by
    rw [sumSpan_eq_finset_sum, Nat.cast_sum, Finset.sum_div]
    let h3 : ℝ := ((h3N : ℝ) / (h3D : ℝ))
    have hh3_pos : 0 < h3 := by dsimp only [h3]; unfold h3N h3D r0N rvD rvN r0D K3; norm_num
    have hsplit := integral_split_uniform (f := f1b) (4 / 5) h3 K3 (fun _ _ => hcont.intervalIntegrable _ _)
    have hend : (4 : ℝ) / 5 + (K3 : ℝ) * h3 = 43 / 50 := by
      dsimp only [h3]; unfold h3N h3D r0N rvD rvN r0D K3; norm_num
    rw [hend] at hsplit
    rw [← hsplit]
    apply Finset.sum_le_sum
    intro i hi
    have hi_lt : i < K3 := Finset.mem_range.mp hi
    set a := (4 : ℝ) / 5 + (i : ℝ) * h3
    set b := (4 : ℝ) / 5 + ((i + 1 : ℕ) : ℝ) * h3
    have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
    have hm_eq : (a + b) / 2 = ((2 * rvN * r0D * K3 + (2 * i + 1) * h3N : ℕ) : ℝ) / ((2 * h3D : ℕ) : ℝ) := by
      dsimp only [a, b, h3]; unfold h3N h3D r0N r0D rvN rvD K3; push_cast; ring
    have hsub_ici : Set.Icc a b ⊆ Set.Ici ((4 : ℝ) / 5) := fun x hx =>
      le_trans (by dsimp only [a]; linarith [mul_nonneg (Nat.cast_nonneg i) (le_of_lt hh3_pos)]) hx.1
    have hmid := midpoint_le_integral_of_convexOn hab hcont.continuousOn (f1b_convexOn.subset hsub_ici (convex_Icc a b))
    have hba : b - a = h3 := by dsimp only [a, b]; push_cast; ring
    rw [hba] at hmid
    have hh3_le : (h3Lo : ℝ) / scaleS ≤ h3 := ratLo_le h3N h3D (by unfold h3D rvD r0D K3; decide)
    have hfm : (f1bLo (2 * rvN * r0D * K3 + (2 * i + 1) * h3N) (2 * h3D) : ℝ) / scaleS ≤ f1b ((a + b) / 2) := by
      rw [hm_eq]
      apply f1bLo_le _ _ (by unfold h3D rvD r0D K3; decide)
      rw [← hm_eq]; dsimp only [a, b, h3]; unfold h3N h3D r0N r0D rvN rvD K3
      have : ((i + 1 : ℕ) : ℝ) ≤ 24 := by exact_mod_cast hi_lt
      nlinarith
    have hpan : (base3Panel (0 + i) : ℝ) / scaleS ≤ h3 * f1b ((a + b) / 2) := by
      simp only [Nat.zero_add]; unfold base3Panel
      exact le_trans (mulLo_le _ _) (mul_le_mul hh3_le hfm (by positivity) (le_of_lt hh3_pos))
    have hb_cast : (4 : ℝ) / 5 + ((i : ℝ) + 1) * h3 = b := by dsimp only [b]; push_cast; ring
    rw [hb_cast]
    exact le_trans hpan hmid
  have hcomb : (baseTotalLo : ℝ) / scaleS =
      ((sumSpan base1Panel 0 K1 : ℕ) : ℝ) / scaleS +
      ((sumSpan base2Panel 0 K2 : ℕ) : ℝ) / scaleS +
      ((sumSpan base3Panel 0 K3 : ℕ) : ℝ) / scaleS := by
    rw [base1_sum_eq, base2_sum_eq, base3_sum_eq, ← base_total_eq]
    push_cast; ring
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (39 / 50))
    (hcont.intervalIntegrable (μ := volume) (39 / 50 : ℝ) (4 / 5))
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (4 / 5))
    (hcont.intervalIntegrable (μ := volume) (4 / 5 : ℝ) (43 / 50))
  linarith only [hseg1, hseg2, hseg3, hcomb, hadd1, hadd2]


noncomputable def gBy (s : ℝ) : ℝ :=
  2 * Real.pi * ((43 : ℝ) / 50 - s) * s ^ 2 * Real.exp (-cL * s ^ 3) *
    (1 - (1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2) ^ 4)

theorem bypass_integral_lb :
    (bypassTotalLo : ℝ) / (scaleS : ℝ) ≤ ∫ s in (0 : ℝ)..((43 : ℝ) / 50), gBy s := by
  rw [← bypass_sum_eq, sumSpan_eq_finset_sum, Nat.cast_sum, Finset.sum_div]
  have hcont : Continuous gBy := by unfold gBy; fun_prop
  let h : ℝ := (43 : ℝ) / (50 * NBy)
  have hh_pos : 0 < h := by dsimp only [h]; unfold NBy; norm_num
  have hsplit := integral_split_uniform (f := gBy) 0 h NBy (fun _ _ => hcont.intervalIntegrable _ _)
  have hend : (0 : ℝ) + (NBy : ℝ) * h = 43 / 50 := by dsimp only [h]; unfold NBy; norm_num
  rw [hend] at hsplit
  rw [← hsplit]
  apply Finset.sum_le_sum
  intro i hi
  have hi_lt : i < NBy := Finset.mem_range.mp hi
  set sa : ℝ := (0 : ℝ) + (i : ℝ) * h
  set sb : ℝ := (0 : ℝ) + ((i + 1 : ℕ) : ℝ) * h
  have hab : sa ≤ sb := by dsimp only [sa, sb]; push_cast; linarith
  have hsa_nn : 0 ≤ sa := by dsimp only [sa]; positivity
  have hsb_le : sb ≤ 43 / 50 := by
    dsimp only [sb, h]; unfold NBy
    have : ((i + 1 : ℕ) : ℝ) ≤ 48 := by exact_mod_cast hi_lt
    nlinarith
  let gainA : ℝ := 1 - (1 - (1 - Real.exp (-v4R * sa ^ 3)) ^ 2) ^ 4
  have hgainA_nn : 0 ≤ gainA := by
    have he1 : Real.exp (-v4R * sa ^ 3) ≤ 1 := Real.exp_le_one_iff.mpr (by unfold v4R vol3DNum vol3DDen; nlinarith [pow_nonneg hsa_nn 3])
    have he0 : 0 ≤ Real.exp (-v4R * sa ^ 3) := le_of_lt (Real.exp_pos _)
    have hp0 : 0 ≤ 1 - Real.exp (-v4R * sa ^ 3) := by linarith
    have hp1 : 1 - Real.exp (-v4R * sa ^ 3) ≤ 1 := by linarith
    have hq0 : 0 ≤ 1 - (1 - Real.exp (-v4R * sa ^ 3)) ^ 2 := by nlinarith
    have hq1 : 1 - (1 - Real.exp (-v4R * sa ^ 3)) ^ 2 ≤ 1 := by nlinarith
    have hq4 : (1 - (1 - Real.exp (-v4R * sa ^ 3)) ^ 2) ^ 4 ≤ 1 := by
      have hq2 : (1 - (1 - Real.exp (-v4R * sa ^ 3)) ^ 2) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    dsimp only [gainA]; linarith
  have hpw : ∀ s ∈ Set.Icc sa sb,
      (2 * Real.pi * ((43 : ℝ) / 50 - s) * s ^ 2) * (Real.exp (-cL * sb ^ 3) * gainA) ≤ gBy s := by
    intro s hs
    have hs_nn : 0 ≤ s := le_trans hsa_nn hs.1
    have hs_le : s ≤ 43 / 50 := le_trans hs.2 hsb_le
    have hpre_nn : 0 ≤ 2 * Real.pi * ((43 : ℝ) / 50 - s) * s ^ 2 := by
      have := Real.pi_pos; positivity [sub_nonneg.mpr hs_le]
    have hex1 : Real.exp (-cL * sb ^ 3) ≤ Real.exp (-cL * s ^ 3) := by
      apply Real.exp_le_exp.mpr
      have hcL : 0 ≤ cL := by unfold cL; positivity [Real.pi_pos]
      have hpow : s ^ 3 ≤ sb ^ 3 := pow_le_pow_left₀ hs_nn hs.2 3
      nlinarith
    have hex2 : Real.exp (-v4R * s ^ 3) ≤ Real.exp (-v4R * sa ^ 3) := by
      apply Real.exp_le_exp.mpr
      have hv4 : 0 ≤ v4R := by unfold v4R vol3DNum vol3DDen; positivity
      have hpow : sa ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hsa_nn hs.1 3
      nlinarith
    have hgain_mono : gainA ≤ 1 - (1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2) ^ 4 := by
      dsimp only [gainA]
      have he1s : Real.exp (-v4R * s ^ 3) ≤ 1 := Real.exp_le_one_iff.mpr (by unfold v4R vol3DNum vol3DDen; nlinarith [pow_nonneg hs_nn 3])
      have he0s : 0 ≤ Real.exp (-v4R * s ^ 3) := le_of_lt (Real.exp_pos _)
      have he1a : Real.exp (-v4R * sa ^ 3) ≤ 1 := Real.exp_le_one_iff.mpr (by unfold v4R vol3DNum vol3DDen; nlinarith [pow_nonneg hsa_nn 3])
      have hp_le : 1 - Real.exp (-v4R * sa ^ 3) ≤ 1 - Real.exp (-v4R * s ^ 3) := by linarith
      have hp_nn : 0 ≤ 1 - Real.exp (-v4R * sa ^ 3) := by linarith
      have hsq : (1 - Real.exp (-v4R * sa ^ 3)) ^ 2 ≤ (1 - Real.exp (-v4R * s ^ 3)) ^ 2 :=
        pow_le_pow_left₀ hp_nn hp_le 2
      have hq_nn : 0 ≤ 1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2 := by nlinarith
      have hq_le : 1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2 ≤ 1 - (1 - Real.exp (-v4R * sa ^ 3)) ^ 2 := by linarith
      have hq4 : (1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2) ^ 4 ≤ (1 - (1 - Real.exp (-v4R * sa ^ 3)) ^ 2) ^ 4 :=
        pow_le_pow_left₀ hq_nn hq_le 4
      linarith
    have hprod : Real.exp (-cL * sb ^ 3) * gainA ≤
        Real.exp (-cL * s ^ 3) * (1 - (1 - (1 - Real.exp (-v4R * s ^ 3)) ^ 2) ^ 4) :=
      mul_le_mul hex1 hgain_mono hgainA_nn (le_of_lt (Real.exp_pos _))
    have := mul_le_mul_of_nonneg_left hprod hpre_nn
    simpa [gBy, mul_assoc] using this
  have hwt_int : ∫ s in sa..sb, 2 * Real.pi * ((43 : ℝ) / 50 - s) * s ^ 2 =
      2 * Real.pi * (((43 : ℝ) / 50) * (sb ^ 3 - sa ^ 3) / 3 - (sb ^ 4 - sa ^ 4) / 4) := by
    have hF : ∀ x ∈ Set.uIcc sa sb,
        HasDerivAt (fun t => 2 * Real.pi * (((43 : ℝ) / 50) * t ^ 3 / 3 - t ^ 4 / 4))
          (2 * Real.pi * ((43 : ℝ) / 50 - x) * x ^ 2) x := by
      intro x _
      have d3 : HasDerivAt (fun t => ((43 : ℝ) / 50) * t ^ 3 / 3) (((43 : ℝ) / 50) * x ^ 2) x :=
        (((hasDerivAt_pow 3 x).const_mul ((43 : ℝ) / 50)).div_const 3).congr_deriv (by ring)
      have d4 : HasDerivAt (fun t => t ^ 4 / 4) (x ^ 3) x :=
        ((hasDerivAt_pow 4 x).div_const 4).congr_deriv (by ring)
      exact ((d3.sub d4).const_mul (2 * Real.pi)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have hint_lb : (2 * Real.pi * (((43 : ℝ) / 50) * (sb ^ 3 - sa ^ 3) / 3 - (sb ^ 4 - sa ^ 4) / 4)) *
      Real.exp (-cL * sb ^ 3) * gainA ≤ ∫ s in sa..sb, gBy s := by
    have hmono := intervalIntegral.integral_mono_on hab
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _) (hcont.intervalIntegrable _ _) hpw
    rw [intervalIntegral.integral_mul_const, hwt_int] at hmono
    simpa [mul_assoc] using hmono
  simp only [Nat.zero_add]
  set ip := i + 1
  set tn := 4 * NBy * (ip * ip * ip - i * i * i) - 3 * (ip * ip * ip * ip - i * i * i * i)
  set wt := mulLo piLo (ratLo (tn * (r0N * r0N * r0N * r0N)) (6 * (NBy * NBy * NBy * NBy) * (r0D * r0D * r0D * r0D)))
  set sbN := ip * r0N
  set sbD := r0D * NBy
  set exb := expNegLo (mulHi cLHi (ratHi (sbN * sbN * sbN) (sbD * sbD * sbD)))
  set saN := i * r0N
  set saD := r0D * NBy
  set exa := expNegHi (mulLo v4Lo (ratLo (saN * saN * saN) (saD * saD * saD)))
  set ph := scaleS - exa
  set ph2 := mulLo ph ph
  set qa := scaleS - ph2
  set qa2 := mulHi qa qa
  set qa4 := mulHi qa2 qa2
  set gain := scaleS - qa4
  have hbp_def : bypassPanel i = mulLo (mulLo wt exb) gain := rfl
  rw [hbp_def]
  have hwt_pos : 0 ≤ 2 * Real.pi * (((43 : ℝ) / 50) * (sb ^ 3 - sa ^ 3) / 3 - (sb ^ 4 - sa ^ 4) / 4) := by
    rw [← hwt_int]
    exact intervalIntegral.integral_nonneg hab (fun s hs => by
      have := Real.pi_pos; have : s ≤ 43 / 50 := le_trans hs.2 hsb_le; positivity [sub_nonneg.mpr this])
  have hsub3 : i * i * i ≤ ip * ip * ip := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hsub4 : i * i * i * i ≤ ip * ip * ip * ip := Nat.mul_le_mul hsub3 (by omega)
  have htn_le : 3 * (ip * ip * ip * ip - i * i * i * i) ≤ 4 * NBy * (ip * ip * ip - i * i * i) := by
    have hip_ge : i ≤ ip := by omega
    have h1 : ip * ip * ip * ip - i * i * i * i = (ip - i) * (ip * ip * ip + ip * ip * i + ip * i * i + i * i * i) := by
      zify [hip_ge, hsub4]; ring
    have h2 : ip * ip * ip - i * i * i = (ip - i) * (ip * ip + ip * i + i * i) := by
      zify [hip_ge, hsub3]; ring
    have h3 : ip ≤ NBy := hi_lt
    have hc1 : i * i * i ≤ ip * i * i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hip_ge)
    have hc2 : ip * i * i ≤ ip * ip * i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hip_ge)
    have hc3 : ip * ip * i ≤ ip * ip * ip := Nat.mul_le_mul_left _ hip_ge
    have h4a : 3 * (ip * ip * ip + ip * ip * i + ip * i * i + i * i * i) ≤
        4 * (ip * ip * ip + ip * ip * i + ip * i * i) := by omega
    have h4b : 4 * (ip * ip * ip + ip * ip * i + ip * i * i) = 4 * ip * (ip * ip + ip * i + i * i) := by ring
    have h5 : 4 * ip * (ip * ip + ip * i + i * i) ≤ 4 * NBy * (ip * ip + ip * i + i * i) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h3)
    have hip1 : ip - i = 1 := by omega
    rw [h1, h2, hip1, one_mul, one_mul]
    exact le_trans h4a (h4b ▸ h5)
  have hwt_eq : ((tn * (r0N * r0N * r0N * r0N) : ℕ) : ℝ) /
      ((6 * (NBy * NBy * NBy * NBy) * (r0D * r0D * r0D * r0D) : ℕ) : ℝ) =
      2 * (((43 : ℝ) / 50) * (sb ^ 3 - sa ^ 3) / 3 - (sb ^ 4 - sa ^ 4) / 4) := by
    dsimp only [tn]
    rw [Nat.cast_mul, Nat.cast_sub htn_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hsub3, Nat.cast_sub hsub4]
    dsimp only [sa, sb, h, ip]; unfold r0N r0D NBy
    push_cast; ring
  have hwt_le : (wt : ℝ) / scaleS ≤
      2 * Real.pi * (((43 : ℝ) / 50) * (sb ^ 3 - sa ^ 3) / 3 - (sb ^ 4 - sa ^ 4) / 4) := by
    dsimp only [wt]
    calc _ ≤ ((piLo : ℝ) / scaleS) * ((ratLo (tn * (r0N * r0N * r0N * r0N))
          (6 * (NBy * NBy * NBy * NBy) * (r0D * r0D * r0D * r0D)) : ℝ) / scaleS) := mulLo_le _ _
      _ ≤ Real.pi * (((tn * (r0N * r0N * r0N * r0N) : ℕ) : ℝ) /
          ((6 * (NBy * NBy * NBy * NBy) * (r0D * r0D * r0D * r0D) : ℕ) : ℝ)) :=
          mul_le_mul piLo_le_pi (ratLo_le _ _ (by unfold NBy r0D; decide)) (by positivity) (le_of_lt Real.pi_pos)
      _ = 2 * Real.pi * (((43 : ℝ) / 50) * (sb ^ 3 - sa ^ 3) / 3 - (sb ^ 4 - sa ^ 4) / 4) := by
          rw [hwt_eq]; ring
  have hexb_le : (exb : ℝ) / scaleS ≤ Real.exp (-cL * sb ^ 3) := by
    dsimp only [exb]
    have hsb3 : sb ^ 3 ≤ ((ratHi (sbN * sbN * sbN) (sbD * sbD * sbD) : ℕ) : ℝ) / scaleS := by
      have hrat := le_ratHi (sbN * sbN * sbN) (sbD * sbD * sbD) (by dsimp only [sbD]; unfold r0D NBy; decide)
      have heq : sb ^ 3 = ((sbN * sbN * sbN : ℕ) : ℝ) / ((sbD * sbD * sbD : ℕ) : ℝ) := by
        dsimp only [sb, h, sbN, sbD, ip]; unfold r0N r0D NBy; push_cast; ring
      rw [heq]; exact hrat
    have hcLnn : 0 ≤ cL := by unfold cL; positivity [Real.pi_pos]
    have harg : cL * sb ^ 3 ≤
        ((mulHi cLHi (ratHi (sbN * sbN * sbN) (sbD * sbD * sbD)) : ℕ) : ℝ) / scaleS :=
      le_trans (mul_le_mul le_cLHi hsb3 (by positivity) (le_trans hcLnn le_cLHi)) (le_mulHi _ _)
    exact le_trans (expNegLo_le _) (Real.exp_le_exp.mpr (by linarith))
  have hexa_ge : Real.exp (-v4R * sa ^ 3) ≤ (exa : ℝ) / scaleS := by
    dsimp only [exa]
    have hsa3 : ((ratLo (saN * saN * saN) (saD * saD * saD) : ℕ) : ℝ) / scaleS ≤ sa ^ 3 := by
      have hrat := ratLo_le (saN * saN * saN) (saD * saD * saD) (by dsimp only [saD]; unfold r0D NBy; decide)
      have heq : ((saN * saN * saN : ℕ) : ℝ) / ((saD * saD * saD : ℕ) : ℝ) = sa ^ 3 := by
        dsimp only [sa, h, saN, saD]; unfold r0N r0D NBy; push_cast; ring
      rwa [heq] at hrat
    have hv4nn : 0 ≤ v4R := by unfold v4R vol3DNum vol3DDen; positivity
    have harg : ((mulLo v4Lo (ratLo (saN * saN * saN) (saD * saD * saD)) : ℕ) : ℝ) / scaleS ≤ v4R * sa ^ 3 :=
      le_trans (mulLo_le _ _) (mul_le_mul v4Lo_le hsa3 (by positivity) hv4nn)
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) (le_expNegHi _)
  have hv4_nn : 0 ≤ v4R := by unfold v4R vol3DNum vol3DDen; positivity
  have hex_le1 : Real.exp (-v4R * sa ^ 3) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg hsa_nn 3])
  have hph_le : (ph : ℝ) / scaleS ≤ 1 - Real.exp (-v4R * sa ^ 3) := by
    have h1 : 0 ≤ 1 - Real.exp (-v4R * sa ^ 3) := by linarith only [hex_le1]
    rw [div_le_iff₀ scaleS_pos]
    apply nat_sub_le_of_nonneg (mul_nonneg h1 (le_of_lt scaleS_pos))
    have hm := mul_le_mul_of_nonneg_right hexa_ge (le_of_lt scaleS_pos)
    rw [div_mul_cancel₀ _ scaleS_ne] at hm; linarith only [hm]
  have hph2_le : (ph2 : ℝ) / scaleS ≤ (1 - Real.exp (-v4R * sa ^ 3)) ^ 2 := by
    calc (ph2 : ℝ) / scaleS ≤ ((ph : ℝ) / scaleS) * ((ph : ℝ) / scaleS) := mulLo_le _ _
      _ ≤ (1 - Real.exp (-v4R * sa ^ 3)) * (1 - Real.exp (-v4R * sa ^ 3)) :=
          mul_le_mul hph_le hph_le (by positivity) (by linarith only [hex_le1])
      _ = (1 - Real.exp (-v4R * sa ^ 3)) ^ 2 := by ring
  have hqa_ge : 1 - (1 - Real.exp (-v4R * sa ^ 3)) ^ 2 ≤ (qa : ℝ) / scaleS := by
    rw [le_div_iff₀ scaleS_pos]
    apply le_nat_sub_cast
    have hm := mul_le_mul_of_nonneg_right hph2_le (le_of_lt scaleS_pos)
    rw [div_mul_cancel₀ _ scaleS_ne] at hm; linarith only [hm]
  have hqa_nn : 0 ≤ 1 - (1 - Real.exp (-v4R * sa ^ 3)) ^ 2 := by
    have he0 : 0 ≤ Real.exp (-v4R * sa ^ 3) := le_of_lt (Real.exp_pos _)
    nlinarith only [hex_le1, he0]
  have hqa2_ge : (1 - (1 - Real.exp (-v4R * sa ^ 3)) ^ 2) ^ 2 ≤ (qa2 : ℝ) / scaleS := by
    calc _ = (1 - (1 - Real.exp (-v4R * sa ^ 3)) ^ 2) * (1 - (1 - Real.exp (-v4R * sa ^ 3)) ^ 2) := by ring
      _ ≤ ((qa : ℝ) / scaleS) * ((qa : ℝ) / scaleS) := mul_le_mul hqa_ge hqa_ge hqa_nn (by positivity)
      _ ≤ (qa2 : ℝ) / scaleS := le_mulHi _ _
  have hqa4_ge : (1 - (1 - Real.exp (-v4R * sa ^ 3)) ^ 2) ^ 4 ≤ (qa4 : ℝ) / scaleS := by
    calc _ = (1 - (1 - Real.exp (-v4R * sa ^ 3)) ^ 2) ^ 2 * (1 - (1 - Real.exp (-v4R * sa ^ 3)) ^ 2) ^ 2 := by ring
      _ ≤ ((qa2 : ℝ) / scaleS) * ((qa2 : ℝ) / scaleS) := mul_le_mul hqa2_ge hqa2_ge (sq_nonneg _) (by positivity)
      _ ≤ (qa4 : ℝ) / scaleS := le_mulHi _ _
  have hgain_le : (gain : ℝ) / scaleS ≤ gainA := by
    rw [div_le_iff₀ scaleS_pos]
    apply nat_sub_le_of_nonneg (mul_nonneg hgainA_nn (le_of_lt scaleS_pos))
    have hm := mul_le_mul_of_nonneg_right hqa4_ge (le_of_lt scaleS_pos)
    rw [div_mul_cancel₀ _ scaleS_ne] at hm; dsimp only [gainA]; linarith only [hm]
  have hprod1 : (mulLo wt exb : ℝ) / scaleS ≤
      (2 * Real.pi * (((43 : ℝ) / 50) * (sb ^ 3 - sa ^ 3) / 3 - (sb ^ 4 - sa ^ 4) / 4)) *
        Real.exp (-cL * sb ^ 3) :=
    le_trans (mulLo_le _ _) (mul_le_mul hwt_le hexb_le (by positivity) hwt_pos)
  have hprod2 : (mulLo (mulLo wt exb) gain : ℝ) / scaleS ≤
      (2 * Real.pi * (((43 : ℝ) / 50) * (sb ^ 3 - sa ^ 3) / 3 - (sb ^ 4 - sa ^ 4) / 4)) *
        Real.exp (-cL * sb ^ 3) * gainA :=
    le_trans (mulLo_le _ _) (mul_le_mul hprod1 hgain_le (by positivity) (mul_nonneg hwt_pos (le_of_lt (Real.exp_pos _))))
  have hsb_cast : (0 : ℝ) + ((i : ℝ) + 1) * h = sb := by dsimp only [sb]; push_cast; ring
  rw [hsb_cast]
  exact le_trans hprod2 hint_lb


theorem exp_neg_cube_convexOn {c : ℝ} (hc : V1 ≤ c) :
    ConvexOn ℝ (Set.Ici ((43 : ℝ) / 50)) (fun r : ℝ => Real.exp (-c * r ^ 3)) := by
  have hd1 : ∀ r : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-c * x ^ 3))
      (-3 * c * r ^ 2 * Real.exp (-c * r ^ 3)) r := fun r =>
    (((hasDerivAt_pow 3 r).const_mul (-c)).exp).congr_deriv (by ring)
  have hd2 : ∀ r : ℝ, HasDerivAt (deriv (fun x : ℝ => Real.exp (-c * x ^ 3)))
      (3 * c * r * (3 * c * r ^ 3 - 2) * Real.exp (-c * r ^ 3)) r := by
    intro r
    have hdeq : deriv (fun x : ℝ => Real.exp (-c * x ^ 3)) =
        fun x => -3 * c * x ^ 2 * Real.exp (-c * x ^ 3) := by ext x; exact (hd1 x).deriv
    rw [hdeq]
    have h1 : HasDerivAt (fun x : ℝ => -3 * c * x ^ 2) (-3 * c * (2 * r)) r :=
      ((hasDerivAt_pow 2 r).const_mul (-3 * c)).congr_deriv (by ring)
    exact (h1.mul (hd1 r)).congr_deriv (by ring)
  apply convexOn_of_deriv2_nonneg' (convex_Ici _)
  · exact fun x _ => (hd1 x).differentiableAt.differentiableWithinAt
  · exact fun x _ => (hd2 x).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv (fun x : ℝ => Real.exp (-c * x ^ 3))) x
    rw [(hd2 x).deriv]
    have hcpos : 0 < c := lt_of_lt_of_le (by unfold V1; positivity [Real.pi_pos]) hc
    have hpow : ((43 : ℝ) / 50) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
    have hcr3 : 2 < c * x ^ 3 := by
      calc (2 : ℝ) < V1 * ((43 : ℝ) / 50) ^ 3 := side_cond_iso_r0_real
        _ ≤ c * ((43 : ℝ) / 50) ^ 3 := mul_le_mul_of_nonneg_right hc (by norm_num)
        _ ≤ c * x ^ 3 := mul_le_mul_of_nonneg_left hpow (le_of_lt hcpos)
    have hx0 : 0 ≤ x := le_trans (by norm_num) hx
    have h1 : 0 ≤ 3 * c * x * (3 * c * x ^ 3 - 2) := mul_nonneg (by nlinarith) (by linarith)
    exact mul_nonneg h1 (le_of_lt (Real.exp_pos _))

theorem r3_exp_neg_cube_convexOn {c : ℝ} (hc : V1 ≤ c) :
    ConvexOn ℝ (Set.Ici ((43 : ℝ) / 50)) (fun r : ℝ => r ^ 3 * Real.exp (-c * r ^ 3)) := by
  have hd1 : ∀ r : ℝ, HasDerivAt (fun x : ℝ => x ^ 3 * Real.exp (-c * x ^ 3))
      (3 * r ^ 2 * (1 - c * r ^ 3) * Real.exp (-c * r ^ 3)) r := fun r =>
    ((hasDerivAt_pow 3 r).mul (((hasDerivAt_pow 3 r).const_mul (-c)).exp)).congr_deriv (by ring)
  have hd2 : ∀ r : ℝ, HasDerivAt (deriv (fun x : ℝ => x ^ 3 * Real.exp (-c * x ^ 3)))
      (3 * r * (3 * (c * r ^ 3) ^ 2 - 8 * (c * r ^ 3) + 2) * Real.exp (-c * r ^ 3)) r := by
    intro r
    have hdeq : deriv (fun x : ℝ => x ^ 3 * Real.exp (-c * x ^ 3)) =
        fun x => (3 * x ^ 2 - 3 * c * x ^ 5) * Real.exp (-c * x ^ 3) := by
      ext x; rw [(hd1 x).deriv]; ring
    rw [hdeq]
    have h1 : HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 3 * c * x ^ 5)
        (6 * r - 15 * c * r ^ 4) r :=
      (((hasDerivAt_pow 2 r).const_mul (3 : ℝ)).sub ((hasDerivAt_pow 5 r).const_mul (3 * c))).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring)
    have h2 := (((hasDerivAt_pow 3 r).const_mul (-c)).exp)
    exact (h1.mul h2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  apply convexOn_of_deriv2_nonneg' (convex_Ici _)
  · exact fun x _ => (hd1 x).differentiableAt.differentiableWithinAt
  · exact fun x _ => (hd2 x).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv (fun x : ℝ => x ^ 3 * Real.exp (-c * x ^ 3))) x
    rw [(hd2 x).deriv]
    have hcpos : 0 < c := lt_of_lt_of_le (by unfold V1; positivity [Real.pi_pos]) hc
    have hpow : ((43 : ℝ) / 50) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
    have hV1r : (5 / 2 : ℝ) < V1 * ((43 : ℝ) / 50) ^ 3 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      unfold V1; nlinarith
    have hcr3 : (5 / 2 : ℝ) < c * x ^ 3 := by
      calc (5 / 2 : ℝ) < V1 * ((43 : ℝ) / 50) ^ 3 := hV1r
        _ ≤ c * ((43 : ℝ) / 50) ^ 3 := mul_le_mul_of_nonneg_right hc (by norm_num)
        _ ≤ c * x ^ 3 := mul_le_mul_of_nonneg_left hpow (le_of_lt hcpos)
    have hx0 : 0 ≤ x := le_trans (by norm_num) hx
    have hfac : 0 ≤ 3 * (c * x ^ 3) ^ 2 - 8 * (c * x ^ 3) + 2 := by
      nlinarith [sq_nonneg (c * x ^ 3 - 5 / 2)]
    exact mul_nonneg (mul_nonneg (by linarith) hfac) (le_of_lt (Real.exp_pos _))

theorem r6_exp_neg_cube_antitoneOn {c : ℝ} (hc : V1 ≤ c) :
    AntitoneOn (fun r : ℝ => r ^ 6 * Real.exp (-c * r ^ 3)) (Set.Ici ((43 : ℝ) / 50)) := by
  have hd1 : ∀ r : ℝ, HasDerivAt (fun x : ℝ => x ^ 6 * Real.exp (-c * x ^ 3))
      (3 * r ^ 5 * (2 - c * r ^ 3) * Real.exp (-c * r ^ 3)) r := fun r =>
    ((hasDerivAt_pow 6 r).mul (((hasDerivAt_pow 3 r).const_mul (-c)).exp)).congr_deriv (by ring)
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x _ => (hd1 x).continuousAt.continuousWithinAt
  · exact fun x _ => (hd1 x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hd1 x).deriv]
    have hcpos : 0 < c := lt_of_lt_of_le (by unfold V1; positivity [Real.pi_pos]) hc
    have hpow : ((43 : ℝ) / 50) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) (le_of_lt hx) 3
    have hcr3 : 2 < c * x ^ 3 := by
      calc (2 : ℝ) < V1 * ((43 : ℝ) / 50) ^ 3 := side_cond_iso_r0_real
        _ ≤ c * ((43 : ℝ) / 50) ^ 3 := mul_le_mul_of_nonneg_right hc (by norm_num)
        _ ≤ c * x ^ 3 := mul_le_mul_of_nonneg_left hpow (le_of_lt hcpos)
    have hx5 : 0 ≤ x ^ 5 := pow_nonneg (le_trans (by norm_num) (le_of_lt hx)) 5
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      (le_of_lt (Real.exp_pos _))

noncomputable def k2Discretized (r : ℝ) : ℝ :=
  2 * Real.pi * r ^ 3 *
    ∑ i ∈ Finset.range Nt,
      ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
        Real.exp (-V2 (((i + 1 : ℕ) : ℝ) / (Nt : ℝ)) * r ^ 3)

noncomputable def k3FacReal (i j : ℕ) : ℝ :=
  if i = 0 ∨ j = 0 then (1 : ℝ) / 6
  else if N3 * N3 ≤ i * i + j * j then
    let cd : ℝ := 2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)
    let cn : ℝ := min (((i * i + j * j - N3 * N3 : ℕ) : ℝ)) cd
    (2 * cd + cn) / (6 * cd)
  else
    let cd : ℝ := 2 * (i : ℝ) * (j : ℝ)
    let diff : ℝ := min (((N3 * N3 - (i * i + j * j) : ℕ) : ℝ)) cd
    (2 * cd - diff) / (6 * cd)

noncomputable def k3Discretized (r : ℝ) : ℝ :=
  16 * Real.pi ^ 2 * r ^ 6 *
    ∑ i ∈ Finset.range N3, ∑ d ∈ Finset.range (N3 - i),
      let j := i + d
      let sym : ℝ := if i = j then 1 else 2
      let w12 : ℝ := sym * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((j + 1) ^ 3 - j ^ 3 : ℕ) : ℝ)) /
        (9 * (N3 : ℝ) ^ 6)
      w12 * k3FacReal i j *
        Real.exp (-(V2 (((i + 1 : ℕ) : ℝ) / (N3 : ℝ)) + V2 (((j + 1 : ℕ) : ℝ) / (N3 : ℝ)) - V1) * r ^ 3)

theorem V2_ge_V1 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : V1 ≤ V2 t := by
  unfold V1 V2
  have : 0 ≤ t - t ^ 3 / 12 := by nlinarith [sq_nonneg t]
  nlinarith [Real.pi_pos]

private lemma sumExpTerms_append (r3 : ℕ) (l1 l2 : List (ℕ × ℕ)) :
    sumExpTerms r3 (l1 ++ l2) = sumExpTerms r3 l1 + sumExpTerms r3 l2 := by
  induction l1 with
  | nil => simp [sumExpTerms]
  | cons p tl ih =>
    rcases p with ⟨w, c⟩
    simp only [List.cons_append, sumExpTerms, ih, Nat.add_assoc]

private lemma sumExpTerms_range_map (r3 : ℕ) (N : ℕ) (f : ℕ → ℕ × ℕ) :
    sumExpTerms r3 ((List.range N).map f) =
      ∑ i ∈ Finset.range N, mulLo (f i).1 (expNegLo (mulHi (f i).2 r3)) := by
  induction N with
  | zero => simp [sumExpTerms]
  | succ m ih =>
    rw [List.range_succ, List.map_append, sumExpTerms_append, ih, Finset.sum_range_succ]
    simp [sumExpTerms]

private lemma sumExpTerms_flatMap_range (r3 : ℕ) (N : ℕ) (g : ℕ → List (ℕ × ℕ)) :
    sumExpTerms r3 ((List.range N).flatMap g) =
      ∑ i ∈ Finset.range N, sumExpTerms r3 (g i) := by
  induction N with
  | zero => simp [sumExpTerms]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, sumExpTerms_append, ih, Finset.sum_range_succ]
    simp

private lemma convexOn_finset_sum {ι : Type*} (s : Finset ι) {t : Set ℝ} (ht : Convex ℝ t)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ t (f i)) :
    ConvexOn ℝ t (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) ht
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem iso_integral_lb :
    (isoTotalLo : ℝ) / (scaleS : ℝ) ≤
      ∫ r in ((43 : ℝ) / 50)..((103 : ℝ) / 50),
        (Real.exp (-V1 * r ^ 3) + k2Discretized r + k3Discretized r) := by
  rw [← iso_sum_eq, sumSpan_eq_finset_sum, Nat.cast_sum, Finset.sum_div]
  let gIso : ℝ → ℝ := fun r => Real.exp (-V1 * r ^ 3) + k2Discretized r + k3Discretized r
  have hcont_k1 : Continuous (fun r : ℝ => Real.exp (-V1 * r ^ 3)) := by fun_prop
  have hcont_k2 : Continuous k2Discretized := by unfold k2Discretized; fun_prop
  have hcont_k3 : Continuous k3Discretized := by unfold k3Discretized; fun_prop
  have hcont_iso : Continuous gIso := (hcont_k1.add hcont_k2).add hcont_k3
  let h : ℝ := (hiIsoN : ℝ) / (hiIsoD : ℝ)
  have hh_pos : 0 < h := by dsimp only [h]; unfold hiIsoN hiIsoD r1N r0D r0N r1D N2; norm_num
  have hsplit := integral_split_uniform (f := gIso) (43 / 50) h N2 (fun _ _ => hcont_iso.intervalIntegrable _ _)
  have hend : (43 : ℝ) / 50 + (N2 : ℝ) * h = 103 / 50 := by
    dsimp only [h]; unfold hiIsoN hiIsoD r1N r0D r0N r1D N2; norm_num
  rw [hend] at hsplit
  rw [← hsplit]
  apply Finset.sum_le_sum
  intro idx hidx
  have hidx_lt : idx < N2 := Finset.mem_range.mp hidx
  set ra : ℝ := (43 : ℝ) / 50 + (idx : ℝ) * h
  set rb : ℝ := (43 : ℝ) / 50 + ((idx + 1 : ℕ) : ℝ) * h
  set rm : ℝ := (ra + rb) / 2
  have hab : ra ≤ rb := by dsimp only [ra, rb]; push_cast; linarith
  have hba : rb - ra = h := by dsimp only [ra, rb]; push_cast; ring
  have hra_ge : (43 : ℝ) / 50 ≤ ra := by
    dsimp only [ra]; linarith [mul_nonneg (Nat.cast_nonneg idx) (le_of_lt hh_pos)]
  have hsub_ici : Set.Icc ra rb ⊆ Set.Ici ((43 : ℝ) / 50) := fun x hx => le_trans hra_ge hx.1
  have hint_split : ∫ r in ra..rb, gIso r =
      (∫ r in ra..rb, Real.exp (-V1 * r ^ 3)) +
      (∫ r in ra..rb, k2Discretized r) +
      (∫ r in ra..rb, k3Discretized r) := by
    dsimp only [gIso]
    have h12 : IntervalIntegrable (fun r => Real.exp (-V1 * r ^ 3) + k2Discretized r) volume ra rb :=
      (hcont_k1.add hcont_k2).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h12 (hcont_k3.intervalIntegrable _ _),
        intervalIntegral.integral_add (hcont_k1.intervalIntegrable _ _) (hcont_k2.intervalIntegrable _ _)]
  have hk1_int : h * Real.exp (-V1 * rm ^ 3) ≤ ∫ r in ra..rb, Real.exp (-V1 * r ^ 3) := by
    rw [← hba]
    exact midpoint_le_integral_of_convexOn hab hcont_k1.continuousOn
      ((exp_neg_cube_convexOn (le_refl V1)).subset hsub_ici (convex_Icc ra rb))
  have hk2_conv : ConvexOn ℝ (Set.Icc ra rb) k2Discretized := by
    have hfun : k2Discretized = fun r =>
        ∑ i ∈ Finset.range Nt,
          (2 * Real.pi * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3))) •
            (r ^ 3 * Real.exp (-V2 (((i + 1 : ℕ) : ℝ) / (Nt : ℝ)) * r ^ 3)) := by
      ext r; unfold k2Discretized; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [smul_eq_mul]; ring
    rw [hfun]
    apply convexOn_finset_sum (Finset.range Nt) (convex_Icc ra rb)
    intro i hi
    have hi_lt : i < Nt := Finset.mem_range.mp hi
    have hcoeff : 0 ≤ 2 * Real.pi * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) := by
      positivity [Real.pi_pos]
    have ht1 : ((i + 1 : ℕ) : ℝ) / (Nt : ℝ) ≤ 1 :=
      (div_le_one (by unfold Nt; norm_num)).mpr (by exact_mod_cast hi_lt)
    exact ((r3_exp_neg_cube_convexOn (V2_ge_V1 (by positivity) ht1)).subset hsub_ici (convex_Icc ra rb)).smul hcoeff
  have hk2_int : h * k2Discretized rm ≤ ∫ r in ra..rb, k2Discretized r := by
    rw [← hba]
    exact midpoint_le_integral_of_convexOn hab hcont_k2.continuousOn hk2_conv
  have hk3_anti : AntitoneOn k3Discretized (Set.Icc ra rb) := by
    intro x hx y hy hxy
    unfold k3Discretized
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i hi
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro d hd
    have hi_lt : i < N3 := Finset.mem_range.mp hi
    have hd_lt : d < N3 - i := Finset.mem_range.mp hd
    have hj_lt : i + d < N3 := by omega
    have ht1i : ((i + 1 : ℕ) : ℝ) / (N3 : ℝ) ≤ 1 :=
      (div_le_one (by unfold N3; norm_num)).mpr (by exact_mod_cast hi_lt)
    have ht1j : ((i + d + 1 : ℕ) : ℝ) / (N3 : ℝ) ≤ 1 :=
      (div_le_one (by unfold N3; norm_num)).mpr (by exact_mod_cast hj_lt)
    have hc_ge : V1 ≤ V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1 := by
      linarith [V2_ge_V1 (by positivity) ht1i, V2_ge_V1 (by positivity) ht1j]
    have hfac_nn : 0 ≤ k3FacReal i (i + d) := by
      unfold k3FacReal
      split_ifs with h0 hge
      · norm_num
      · positivity
      · have hcd : (0 : ℝ) < 2 * (i : ℝ) * ((i + d : ℕ) : ℝ) := by
          have hi0 : 0 < i := by omega
          have hj0 : 0 < i + d := by omega
          positivity
        have hmin : min (((N3 * N3 - (i * i + (i + d) * (i + d)) : ℕ) : ℝ))
            (2 * (i : ℝ) * ((i + d : ℕ) : ℝ)) ≤ 2 * (i : ℝ) * ((i + d : ℕ) : ℝ) := min_le_right _ _
        exact div_nonneg (by linarith) (by positivity)
    have hw_nn : 0 ≤ 16 * Real.pi ^ 2 *
        ((if i = i + d then (1 : ℝ) else 2) *
          ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) /
          (9 * (N3 : ℝ) ^ 6) * k3FacReal i (i + d)) := by
      have hsym : (0 : ℝ) ≤ if i = i + d then 1 else 2 := by split_ifs <;> norm_num
      positivity [Real.pi_pos, hfac_nn, hsym]
    have hanti_r6 := r6_exp_neg_cube_antitoneOn hc_ge (hsub_ici hx) (hsub_ici hy) hxy
    have hmul := mul_le_mul_of_nonneg_left hanti_r6 hw_nn
    have hL : 16 * Real.pi ^ 2 * y ^ 6 *
        ((if i = i + d then (1 : ℝ) else 2) *
          ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) /
          (9 * (N3 : ℝ) ^ 6) * k3FacReal i (i + d) *
          Real.exp (-(V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * y ^ 3)) =
        16 * Real.pi ^ 2 *
          ((if i = i + d then (1 : ℝ) else 2) *
            ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) /
            (9 * (N3 : ℝ) ^ 6) * k3FacReal i (i + d)) *
          (y ^ 6 * Real.exp (-(V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * y ^ 3)) := by ring
    have hR : 16 * Real.pi ^ 2 * x ^ 6 *
        ((if i = i + d then (1 : ℝ) else 2) *
          ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) /
          (9 * (N3 : ℝ) ^ 6) * k3FacReal i (i + d) *
          Real.exp (-(V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * x ^ 3)) =
        16 * Real.pi ^ 2 *
          ((if i = i + d then (1 : ℝ) else 2) *
            ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((i + d + 1) ^ 3 - (i + d) ^ 3 : ℕ) : ℝ)) /
            (9 * (N3 : ℝ) ^ 6) * k3FacReal i (i + d)) *
          (x ^ 6 * Real.exp (-(V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((i + d + 1 : ℕ) : ℝ) / N3) - V1) * x ^ 3)) := by ring
    dsimp only; rw [hL, hR]; exact hmul
  have hk3_int : h * k3Discretized rb ≤ ∫ r in ra..rb, k3Discretized r := by
    rw [← hba]
    exact right_rect_le_integral_of_antitoneOn hab hcont_k3.continuousOn hk3_anti
  simp only [Nat.zero_add]; unfold isoPanelLo; dsimp only
  set rmN := 2 * r0N * r1D * N2 + (2 * idx + 1) * hiIsoN
  set rmD := 2 * hiIsoD
  set rbN := r0N * r1D * N2 + (idx + 1) * hiIsoN
  set rbD := hiIsoD
  have hrm_eq : rm = (rmN : ℝ) / (rmD : ℝ) := by
    dsimp only [rm, ra, rb, h, rmN, rmD]; unfold hiIsoN hiIsoD r0N r0D r1N r1D N2; push_cast; ring
  have hrb_eq : rb = (rbN : ℝ) / (rbD : ℝ) := by
    dsimp only [rb, h, rbN, rbD]; unfold hiIsoN hiIsoD r0N r0D r1N r1D N2; push_cast; ring
  have hrm3_lo : (ratLo (rmN * rmN * rmN) (rmD * rmD * rmD) : ℝ) / scaleS ≤ rm ^ 3 := by
    have hrat := ratLo_le (rmN * rmN * rmN) (rmD * rmD * rmD) (by dsimp only [rmD]; unfold hiIsoD r0D r1D N2; decide)
    have heq : ((rmN * rmN * rmN : ℕ) : ℝ) / ((rmD * rmD * rmD : ℕ) : ℝ) = rm ^ 3 := by
      rw [hrm_eq]; push_cast; ring
    rwa [heq] at hrat
  have hrm3_hi : rm ^ 3 ≤ (ratHi (rmN * rmN * rmN) (rmD * rmD * rmD) : ℝ) / scaleS := by
    have hrat := le_ratHi (rmN * rmN * rmN) (rmD * rmD * rmD) (by dsimp only [rmD]; unfold hiIsoD r0D r1D N2; decide)
    have heq : rm ^ 3 = ((rmN * rmN * rmN : ℕ) : ℝ) / ((rmD * rmD * rmD : ℕ) : ℝ) := by
      rw [hrm_eq]; push_cast; ring
    rw [heq]; exact hrat
  have hrb3_lo : (ratLo (rbN * rbN * rbN) (rbD * rbD * rbD) : ℝ) / scaleS ≤ rb ^ 3 := by
    have hrat := ratLo_le (rbN * rbN * rbN) (rbD * rbD * rbD) (by dsimp only [rbD]; unfold hiIsoD r0D r1D N2; decide)
    have heq : ((rbN * rbN * rbN : ℕ) : ℝ) / ((rbD * rbD * rbD : ℕ) : ℝ) = rb ^ 3 := by
      rw [hrb_eq]; push_cast; ring
    rwa [heq] at hrat
  have hrb3_hi : rb ^ 3 ≤ (ratHi (rbN * rbN * rbN) (rbD * rbD * rbD) : ℝ) / scaleS := by
    have hrat := le_ratHi (rbN * rbN * rbN) (rbD * rbD * rbD) (by dsimp only [rbD]; unfold hiIsoD r0D r1D N2; decide)
    have heq : rb ^ 3 = ((rbN * rbN * rbN : ℕ) : ℝ) / ((rbD * rbD * rbD : ℕ) : ℝ) := by
      rw [hrb_eq]; push_cast; ring
    rw [heq]; exact hrat
  have hrm_nn : 0 ≤ rm := by dsimp only [rm]; linarith [hra_ge, hab]
  have hrb_nn : 0 ≤ rb := le_trans (le_trans (by norm_num) hra_ge) hab
  have hk1_le : (expNegLo (mulHi v1Hi (ratHi (rmN * rmN * rmN) (rmD * rmD * rmD))) : ℝ) / scaleS ≤
      Real.exp (-V1 * rm ^ 3) := by
    have harg : V1 * rm ^ 3 ≤
        (mulHi v1Hi (ratHi (rmN * rmN * rmN) (rmD * rmD * rmD)) : ℝ) / scaleS :=
      le_trans (mul_le_mul le_v1Hi hrm3_hi (by positivity) (by positivity))
        (le_mulHi _ _)
    exact le_trans (expNegLo_le _) (Real.exp_le_exp.mpr (by linarith))
  have hk2_le : (mulLo (mulLo twoPiLo (ratLo (rmN * rmN * rmN) (rmD * rmD * rmD)))
      (sumExpTerms (ratHi (rmN * rmN * rmN) (rmD * rmD * rmD)) k2Table) : ℝ) / scaleS ≤
      k2Discretized rm := by
    rw [k2Table_eq]; unfold mkK2Terms
    rw [sumExpTerms_range_map]
    unfold k2Discretized
    have h2pi : (twoPiLo : ℝ) / scaleS ≤ 2 * Real.pi := by
      unfold twoPiLo; push_cast; rw [mul_div_assoc]; linarith [piLo_le_pi]
    have hpre : (mulLo twoPiLo (ratLo (rmN * rmN * rmN) (rmD * rmD * rmD)) : ℝ) / scaleS ≤
        2 * Real.pi * rm ^ 3 :=
      le_trans (mulLo_le _ _) (mul_le_mul h2pi hrm3_lo (by positivity) (by positivity [Real.pi_pos]))
    have hsum : ((∑ i ∈ Finset.range Nt, mulLo (mkK2Term i).1
        (expNegLo (mulHi (mkK2Term i).2 (ratHi (rmN * rmN * rmN) (rmD * rmD * rmD)))) : ℕ) : ℝ) / scaleS ≤
        ∑ i ∈ Finset.range Nt, ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) *
          Real.exp (-V2 (((i + 1 : ℕ) : ℝ) / Nt) * rm ^ 3) := by
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_le_sum; intro i hi
      have hi_lt : i < Nt := Finset.mem_range.mp hi
      unfold mkK2Term; dsimp only
      have hw : (ratLo ((i + 1) * (i + 1) * (i + 1) - i * i * i) (3 * Nt * Nt * Nt) : ℝ) / scaleS ≤
          ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) := by
        have hrat := ratLo_le ((i + 1) * (i + 1) * (i + 1) - i * i * i) (3 * Nt * Nt * Nt) (by unfold Nt; decide)
        have heqN : (i + 1) * (i + 1) * (i + 1) - i * i * i = (i + 1) ^ 3 - i ^ 3 := by
          congr 1 <;> ring
        have heqR : ((((i + 1) * (i + 1) * (i + 1) - i * i * i : ℕ) : ℝ) / ((3 * Nt * Nt * Nt : ℕ) : ℝ)) =
            ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) / (3 * (Nt : ℝ) ^ 3)) := by
          rw [heqN]; push_cast; ring
        rwa [heqR] at hrat
      have hc : V2 (((i + 1 : ℕ) : ℝ) / Nt) ≤ (v2Hi (i + 1) Nt : ℝ) / scaleS :=
        le_v2Hi (i + 1) Nt (by unfold Nt; decide) hi_lt
      have hv2_nn : 0 ≤ V2 (((i + 1 : ℕ) : ℝ) / Nt) :=
        le_trans (by unfold V1; positivity [Real.pi_pos])
          (V2_ge_V1 (by positivity) ((div_le_one (by unfold Nt; norm_num)).mpr (by exact_mod_cast hi_lt)))
      have harg : V2 (((i + 1 : ℕ) : ℝ) / Nt) * rm ^ 3 ≤
          (mulHi (v2Hi (i + 1) Nt) (ratHi (rmN * rmN * rmN) (rmD * rmD * rmD)) : ℝ) / scaleS :=
        le_trans (mul_le_mul hc hrm3_hi (by positivity) (le_trans hv2_nn hc)) (le_mulHi _ _)
      have hex : (expNegLo (mulHi (v2Hi (i + 1) Nt) (ratHi (rmN * rmN * rmN) (rmD * rmD * rmD))) : ℝ) / scaleS ≤
          Real.exp (-V2 (((i + 1 : ℕ) : ℝ) / Nt) * rm ^ 3) :=
        le_trans (expNegLo_le _) (Real.exp_le_exp.mpr (by linarith))
      exact le_trans (mulLo_le _ _) (mul_le_mul hw hex (by positivity) (by positivity))
    exact le_trans (mulLo_le _ _) (mul_le_mul hpre hsum (by positivity) (by positivity [Real.pi_pos]))
  have hk3_le : (mulLo (mulLo sixteenPi2Lo (mulLo (ratLo (rbN * rbN * rbN) (rbD * rbD * rbD))
      (ratLo (rbN * rbN * rbN) (rbD * rbD * rbD))))
      (sumExpTerms (ratHi (rbN * rbN * rbN) (rbD * rbD * rbD)) k3Table) : ℝ) / scaleS ≤
      k3Discretized rb := by
    rw [k3Table_eq]; unfold mkK3Terms
    rw [sumExpTerms_flatMap_range]
    unfold k3Discretized
    have h16pi2 : (sixteenPi2Lo : ℝ) / scaleS ≤ 16 * Real.pi ^ 2 := by
      unfold sixteenPi2Lo; push_cast; rw [mul_div_assoc]
      have hsq : (mulLo piLo piLo : ℝ) / scaleS ≤ Real.pi ^ 2 := by
        rw [sq]; exact le_trans (mulLo_le _ _) (mul_le_mul piLo_le_pi piLo_le_pi (by positivity) (le_of_lt Real.pi_pos))
      linarith
    have hrb6 : (mulLo (ratLo (rbN * rbN * rbN) (rbD * rbD * rbD))
        (ratLo (rbN * rbN * rbN) (rbD * rbD * rbD)) : ℝ) / scaleS ≤ rb ^ 6 := by
      calc _ ≤ ((ratLo (rbN * rbN * rbN) (rbD * rbD * rbD) : ℝ) / scaleS) *
            ((ratLo (rbN * rbN * rbN) (rbD * rbD * rbD) : ℝ) / scaleS) := mulLo_le _ _
        _ ≤ rb ^ 3 * rb ^ 3 := mul_le_mul hrb3_lo hrb3_lo (by positivity) (by positivity)
        _ = rb ^ 6 := by ring
    have hpre : (mulLo sixteenPi2Lo (mulLo (ratLo (rbN * rbN * rbN) (rbD * rbD * rbD))
        (ratLo (rbN * rbN * rbN) (rbD * rbD * rbD))) : ℝ) / scaleS ≤ 16 * Real.pi ^ 2 * rb ^ 6 :=
      le_trans (mulLo_le _ _) (mul_le_mul h16pi2 hrb6 (by positivity) (by positivity [Real.pi_pos]))
    have hsum : ((∑ i ∈ Finset.range N3,
        sumExpTerms (ratHi (rbN * rbN * rbN) (rbD * rbD * rbD)) (mkK3Row i) : ℕ) : ℝ) / scaleS ≤
        ∑ i ∈ Finset.range N3, ∑ d ∈ Finset.range (N3 - i),
          let j := i + d
          let sym : ℝ := if i = j then 1 else 2
          let w12 : ℝ := sym * ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((j + 1) ^ 3 - j ^ 3 : ℕ) : ℝ)) /
            (9 * (N3 : ℝ) ^ 6)
          w12 * k3FacReal i j *
            Real.exp (-(V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1) * rb ^ 3) := by
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_le_sum; intro i hi
      have hi_lt : i < N3 := Finset.mem_range.mp hi
      unfold mkK3Row; rw [sumExpTerms_range_map, Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_le_sum; intro d hd
      have hd_lt : d < N3 - i := Finset.mem_range.mp hd
      set j := i + d
      have hj_lt : j < N3 := by omega
      unfold mkK3Pair; dsimp only
      have hw12_le : (ratLo ((if (i == j) = true then 1 else 2) *
          ((i + 1) * (i + 1) * (i + 1) - i * i * i) *
          ((j + 1) * (j + 1) * (j + 1) - j * j * j)) (9 * N3 * N3 * N3 * N3 * N3 * N3) : ℝ) / scaleS ≤
          (if i = j then (1 : ℝ) else 2) *
            ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((j + 1) ^ 3 - j ^ 3 : ℕ) : ℝ)) / (9 * (N3 : ℝ) ^ 6) := by
        have := ratLo_le ((if (i == j) = true then 1 else 2) *
          ((i + 1) * (i + 1) * (i + 1) - i * i * i) *
          ((j + 1) * (j + 1) * (j + 1) - j * j * j)) (9 * N3 * N3 * N3 * N3 * N3 * N3) (by unfold N3; decide)
        refine le_trans this ?_
        have hsym : (if (i == j) = true then (1 : ℝ) else 2) = if i = j then 1 else 2 := by
          by_cases h : i = j <;> simp [h]
        have hp1 : (i + 1) * (i + 1) * (i + 1) = (i + 1) ^ 3 := by ring
        have hp2 : i * i * i = i ^ 3 := by ring
        have hp3 : (j + 1) * (j + 1) * (j + 1) = (j + 1) ^ 3 := by ring
        have hp4 : j * j * j = j ^ 3 := by ring
        rw [hp1, hp2, hp3, hp4]; push_cast; rw [hsym]; ring_nf; rfl
      have hfac_le : (((if (i == 0 || j == 0) = true then ratLo 1 6
          else if N3 * N3 ≤ i * i + j * j then
            ratLo (2 * (2 * (i + 1) * (j + 1)) + Nat.min (i * i + j * j - N3 * N3) (2 * (i + 1) * (j + 1)))
              (6 * (2 * (i + 1) * (j + 1)))
          else
            ratLo (2 * (2 * i * j) - Nat.min (N3 * N3 - (i * i + j * j)) (2 * i * j))
              (6 * (2 * i * j))) : ℕ) : ℝ) / scaleS ≤ k3FacReal i j := by
        unfold k3FacReal
        by_cases h0 : i = 0 ∨ j = 0
        · have hb : (i == 0 || j == 0) = true := by
            rcases h0 with hi0 | hj0
            · simp [hi0]
            · simp [hj0]
          simp only [hb, h0, ↓reduceIte]
          simpa using ratLo_le 1 6 (by decide)
        · have hb : (i == 0 || j == 0) = false := by
            push Not at h0; simp [h0.1, h0.2]
          simp only [hb, Bool.false_eq_true, h0, ↓reduceIte]
          by_cases hge : N3 * N3 ≤ i * i + j * j
          · simp only [hge, ↓reduceIte]
            have := ratLo_le (2 * (2 * (i + 1) * (j + 1)) + Nat.min (i * i + j * j - N3 * N3) (2 * (i + 1) * (j + 1)))
              (6 * (2 * (i + 1) * (j + 1))) (by positivity)
            refine le_trans this ?_
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_min, Nat.cast_ofNat]; rfl
          · simp only [hge, ↓reduceIte]
            have hi0 : 0 < i := by omega
            have hj0 : 0 < j := by omega
            have := ratLo_le (2 * (2 * i * j) - Nat.min (N3 * N3 - (i * i + j * j)) (2 * i * j))
              (6 * (2 * i * j)) (by positivity)
            refine le_trans this ?_
            have hle_sub : Nat.min (N3 * N3 - (i * i + j * j)) (2 * i * j) ≤ 2 * (2 * i * j) :=
              le_trans (Nat.min_le_right _ _) (by omega)
            rw [Nat.cast_sub hle_sub]
            simp only [Nat.cast_mul, Nat.cast_min, Nat.cast_ofNat]; rfl
      have hw_comb : (mulLo (ratLo ((if (i == j) = true then 1 else 2) *
          ((i + 1) * (i + 1) * (i + 1) - i * i * i) *
          ((j + 1) * (j + 1) * (j + 1) - j * j * j)) (9 * N3 * N3 * N3 * N3 * N3 * N3))
          (if (i == 0 || j == 0) = true then ratLo 1 6
           else if N3 * N3 ≤ i * i + j * j then
             ratLo (2 * (2 * (i + 1) * (j + 1)) + Nat.min (i * i + j * j - N3 * N3) (2 * (i + 1) * (j + 1)))
               (6 * (2 * (i + 1) * (j + 1)))
           else
             ratLo (2 * (2 * i * j) - Nat.min (N3 * N3 - (i * i + j * j)) (2 * i * j))
               (6 * (2 * i * j))) : ℝ) / scaleS ≤
          (if i = j then (1 : ℝ) else 2) *
            ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((j + 1) ^ 3 - j ^ 3 : ℕ) : ℝ)) / (9 * (N3 : ℝ) ^ 6) *
            k3FacReal i j :=
        le_trans (mulLo_le _ _) (mul_le_mul hw12_le hfac_le (by positivity) (by
          have : (0 : ℝ) ≤ if i = j then 1 else 2 := by split_ifs <;> norm_num
          positivity))
      have hc1 : V2 (((i + 1 : ℕ) : ℝ) / N3) ≤ (v2Hi (i + 1) N3 : ℝ) / scaleS :=
        le_v2Hi (i + 1) N3 (by unfold N3; decide) hi_lt
      have hc2 : V2 (((j + 1 : ℕ) : ℝ) / N3) ≤ (v2Hi (j + 1) N3 : ℝ) / scaleS :=
        le_v2Hi (j + 1) N3 (by unfold N3; decide) hj_lt
      have hcv : V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1 ≤
          ((v2Hi (i + 1) N3 + v2Hi (j + 1) N3 - v1Lo : ℕ) : ℝ) / scaleS := by
        rw [le_div_iff₀ scaleS_pos]
        apply le_nat_sub_cast
        have h1 : (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1) * scaleS ≤
            ((v2Hi (i + 1) N3 : ℝ) / scaleS + (v2Hi (j + 1) N3 : ℝ) / scaleS - (v1Lo : ℝ) / scaleS) * scaleS :=
          mul_le_mul_of_nonneg_right (by linarith [hc1, hc2, v1Lo_le]) (le_of_lt scaleS_pos)
        have h2 : ((v2Hi (i + 1) N3 : ℝ) / scaleS + (v2Hi (j + 1) N3 : ℝ) / scaleS - (v1Lo : ℝ) / scaleS) * scaleS =
            (v2Hi (i + 1) N3 : ℝ) + (v2Hi (j + 1) N3 : ℝ) - (v1Lo : ℝ) := by
          rw [sub_mul, add_mul, div_mul_cancel₀ _ scaleS_ne, div_mul_cancel₀ _ scaleS_ne,
              div_mul_cancel₀ _ scaleS_ne]
        rw [h2] at h1
        rw [Nat.cast_add (v2Hi (i + 1) N3) (v2Hi (j + 1) N3)]; exact h1
      have hcv_nn : 0 ≤ V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1 := by
        have ht1i : ((i + 1 : ℕ) : ℝ) / N3 ≤ 1 := (div_le_one (by unfold N3; norm_num)).mpr (by exact_mod_cast hi_lt)
        have ht1j : ((j + 1 : ℕ) : ℝ) / N3 ≤ 1 := (div_le_one (by unfold N3; norm_num)).mpr (by exact_mod_cast hj_lt)
        linarith [V2_ge_V1 (by positivity) ht1i, V2_ge_V1 (by positivity) ht1j,
          show (0 : ℝ) < V1 by unfold V1; positivity [Real.pi_pos]]
      have harg : (V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1) * rb ^ 3 ≤
          (mulHi (v2Hi (i + 1) N3 + v2Hi (j + 1) N3 - v1Lo)
            (ratHi (rbN * rbN * rbN) (rbD * rbD * rbD)) : ℝ) / scaleS :=
        le_trans (mul_le_mul hcv hrb3_hi (by positivity) (le_trans hcv_nn hcv)) (le_mulHi _ _)
      have hex : (expNegLo (mulHi (v2Hi (i + 1) N3 + v2Hi (j + 1) N3 - v1Lo)
          (ratHi (rbN * rbN * rbN) (rbD * rbD * rbD))) : ℝ) / scaleS ≤
          Real.exp (-(V2 (((i + 1 : ℕ) : ℝ) / N3) + V2 (((j + 1 : ℕ) : ℝ) / N3) - V1) * rb ^ 3) :=
        le_trans (expNegLo_le _) (Real.exp_le_exp.mpr (by linarith))
      exact le_trans (mulLo_le _ _) (mul_le_mul hw_comb hex (by positivity) (by
        have h1 : 0 ≤ (if i = j then (1 : ℝ) else 2) *
            ((((i + 1) ^ 3 - i ^ 3 : ℕ) : ℝ) * (((j + 1) ^ 3 - j ^ 3 : ℕ) : ℝ)) / (9 * (N3 : ℝ) ^ 6) := by
          have : (0 : ℝ) ≤ if i = j then 1 else 2 := by split_ifs <;> norm_num
          positivity
        exact le_trans (by positivity) hw_comb))
    exact le_trans (mulLo_le _ _) (mul_le_mul hpre hsum (by positivity) (by positivity [Real.pi_pos]))
  have hh_le : (hIsoLo : ℝ) / scaleS ≤ h := ratLo_le hiIsoN hiIsoD (by unfold hiIsoD r0D r1D N2; decide)
  have hsum3 : ((expNegLo (mulHi v1Hi (ratHi (rmN * rmN * rmN) (rmD * rmD * rmD))) +
      mulLo (mulLo twoPiLo (ratLo (rmN * rmN * rmN) (rmD * rmD * rmD)))
        (sumExpTerms (ratHi (rmN * rmN * rmN) (rmD * rmD * rmD)) k2Table) +
      mulLo (mulLo sixteenPi2Lo (mulLo (ratLo (rbN * rbN * rbN) (rbD * rbD * rbD))
        (ratLo (rbN * rbN * rbN) (rbD * rbD * rbD))))
        (sumExpTerms (ratHi (rbN * rbN * rbN) (rbD * rbD * rbD)) k3Table) : ℕ) : ℝ) / scaleS ≤
      Real.exp (-V1 * rm ^ 3) + k2Discretized rm + k3Discretized rb := by
    push_cast; rw [add_div, add_div]; linarith
  have hpanel : (mulLo hIsoLo _ : ℝ) / scaleS ≤
      h * (Real.exp (-V1 * rm ^ 3) + k2Discretized rm + k3Discretized rb) :=
    le_trans (mulLo_le _ _) (mul_le_mul hh_le hsum3 (by positivity) (le_of_lt hh_pos))
  have hrb_cast : (43 : ℝ) / 50 + ((idx : ℝ) + 1) * h = rb := by dsimp only [rb]; push_cast; ring
  rw [hrb_cast, hint_split]
  linarith


theorem cert_total_gt_6390 :
    (6390 : ℝ) / 10000 <
      (baseTotalLo : ℝ) / (scaleS : ℝ) +
      (bypassTotalLo : ℝ) / (scaleS : ℝ) +
      (isoTotalLo : ℝ) / (scaleS : ℝ) := by
  have h1 : (6390 : ℝ) / 10000 ≤ (ratHi 6390 10000 : ℝ) / scaleS :=
    by simpa using le_ratHi 6390 10000 (by decide)
  have h2 : (ratHi 6390 10000 : ℝ) / scaleS < (emstTotalLo : ℝ) / scaleS :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr emst_gt_6390) scaleS_pos
  have h3 : (emstTotalLo : ℝ) / scaleS =
      (baseTotalLo : ℝ) / scaleS + (bypassTotalLo : ℝ) / scaleS + (isoTotalLo : ℝ) / scaleS := by
    rw [← emst_total_eq]; push_cast; ring
  linarith

end Poisson109b
