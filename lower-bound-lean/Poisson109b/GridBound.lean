module

public import Poisson109b.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace Poisson109b

open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology

lemma treeLength_nonneg {m : ℕ} (T : SimpleGraph (Fin m)) (Z : Fin m → Point3) :
    0 ≤ treeLength T Z := by
  unfold treeLength
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact dist_nonneg
    · exact le_rfl

lemma mstSet_nonempty {n : ℕ} (hn : 1 ≤ n) (P : Fin n → Point3) :
    { L : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ treeLength T P = L }.Nonempty :=
  ⟨treeLength (SimpleGraph.pathGraph n) P, SimpleGraph.pathGraph n,
    SimpleGraph.isTree_pathGraph.mpr (by omega), rfl⟩

lemma mstSet_bddBelow {n : ℕ} (P : Fin n → Point3) :
    BddBelow { L : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ treeLength T P = L } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨T, _, rfl⟩
  exact treeLength_nonneg T P

theorem mstLen_nonneg {n : ℕ} (P : Fin n → Point3) : 0 ≤ mstLen P := by
  unfold mstLen
  by_cases hne : { L : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ treeLength T P = L }.Nonempty
  · refine le_csInf hne ?_
    rintro _ ⟨T, _, rfl⟩
    exact treeLength_nonneg T P
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

theorem mstLen_le_treeLength {n : ℕ} (P : Fin n → Point3) (T : SimpleGraph (Fin n))
    (hT : T.IsTree) : mstLen P ≤ treeLength T P :=
  csInf_le (mstSet_bddBelow P) ⟨T, hT, rfl⟩

lemma dist_le_sum_abs_point3 (x y : Point3) :
    dist x y ≤ |x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| := by
  rw [EuclideanSpace.dist_eq]
  have h0 : 0 ≤ |x 0 - y 0| := abs_nonneg _
  have h1 : 0 ≤ |x 1 - y 1| := abs_nonneg _
  have h2 : 0 ≤ |x 2 - y 2| := abs_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by linarith, ?_⟩
  rw [Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  have s0 : |x 0 - y 0| ^ 2 = (x 0 - y 0) ^ 2 := sq_abs _
  have s1 : |x 1 - y 1| ^ 2 = (x 1 - y 1) ^ 2 := sq_abs _
  have s2 : |x 2 - y 2| ^ 2 = (x 2 - y 2) ^ 2 := sq_abs _
  nlinarith

def permPathGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.comap σ.symm (SimpleGraph.pathGraph n)

lemma permPathGraph_isTree {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (permPathGraph σ).IsTree := by
  have hiso : permPathGraph σ ≃g SimpleGraph.pathGraph n :=
    { toEquiv := σ.symm
      map_rel_iff' := Iff.rfl }
  exact hiso.isTree_iff.mpr (SimpleGraph.isTree_pathGraph.mpr (by omega))

lemma treeLength_permPathGraph {n : ℕ} (P : Fin n → Point3) (σ : Equiv.Perm (Fin n)) :
    treeLength (permPathGraph σ) P =
      ∑ k : Fin (n - 1), dist (P (σ ⟨k.1, by omega⟩)) (P (σ ⟨k.1 + 1, by omega⟩)) := by
  unfold treeLength permPathGraph
  trans ((1 : ℝ) / ((1 : ℝ) + (1 : ℝ))) *
      ∑ u : Fin n, ∑ v : Fin n, if (SimpleGraph.pathGraph n).Adj u v then dist (P (σ u)) (P (σ v)) else 0
  · congr 1
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [SimpleGraph.comap_adj, Equiv.symm_apply_apply]
  have hpath : ∀ u v : Fin n,
      (SimpleGraph.pathGraph n).Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 := by
    intro u v; exact SimpleGraph.pathGraph_adj
  have hsplit : ∀ u : Fin n,
      (∑ v : Fin n, if (SimpleGraph.pathGraph n).Adj u v then dist (P (σ u)) (P (σ v)) else 0) =
      (if h : u.1 + 1 < n then dist (P (σ u)) (P (σ ⟨u.1 + 1, h⟩)) else 0) +
      (if h : 0 < u.1 then dist (P (σ u)) (P (σ ⟨u.1 - 1, by omega⟩)) else 0) := by
    intro u
    have hdisj : ∀ v : Fin n,
        (if (SimpleGraph.pathGraph n).Adj u v then dist (P (σ u)) (P (σ v)) else 0) =
        (if u.1 + 1 = v.1 then dist (P (σ u)) (P (σ v)) else 0) +
        (if v.1 + 1 = u.1 then dist (P (σ u)) (P (σ v)) else 0) := by
      intro v
      simp only [hpath]
      by_cases h1 : u.1 + 1 = v.1
      · have h2 : ¬ v.1 + 1 = u.1 := by omega
        simp [h1, h2]
      · by_cases h2 : v.1 + 1 = u.1
        · simp [h1, h2]
        · simp [h1, h2]
    simp_rw [hdisj, Finset.sum_add_distrib]
    congr 1
    · by_cases h : u.1 + 1 < n
      · rw [Finset.sum_eq_single (⟨u.1 + 1, h⟩ : Fin n)]
        · simp [h]
        · intro v _ hne
          have hv : u.1 + 1 ≠ v.1 := fun heq => hne (Fin.ext heq.symm)
          simp [hv]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · simp only [h, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro v _
        have hv : u.1 + 1 ≠ v.1 := by omega
        simp [hv]
    · by_cases h : 0 < u.1
      · rw [Finset.sum_eq_single (⟨u.1 - 1, by omega⟩ : Fin n)]
        · simp [h, show u.1 - 1 + 1 = u.1 by omega]
        · intro v _ hne
          have hv : v.1 + 1 ≠ u.1 := fun heq => hne (Fin.ext (show v.1 = u.1 - 1 by omega))
          simp [hv]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · simp only [h, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro v _
        have hv : v.1 + 1 ≠ u.1 := by omega
        simp [hv]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ u : Fin n, if h : u.1 + 1 < n then dist (P (σ u)) (P (σ ⟨u.1 + 1, h⟩)) else 0) =
      ∑ k : Fin (n - 1), dist (P (σ ⟨k.1, by omega⟩)) (P (σ ⟨k.1 + 1, by omega⟩)) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last m).1 + 1 < m + 1 := by simp
      simp only [hlast, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : k.1 + 1 < m + 1 := by omega
      simp only [Fin.val_castSucc, hk, ↓reduceDIte]
      rfl
  have h2 : (∑ u : Fin n, if h : 0 < u.1 then dist (P (σ u)) (P (σ ⟨u.1 - 1, by omega⟩)) else 0) =
      ∑ k : Fin (n - 1), dist (P (σ ⟨k.1, by omega⟩)) (P (σ ⟨k.1 + 1, by omega⟩)) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fin.val_succ, Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel]
      exact dist_comm _ _
  rw [h1, h2]
  ring

private lemma bucket_diff_le {m : ℕ} (hm : 1 ≤ m) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (heq : min (m - 1) ⌊(m : ℝ) * x⌋₊ = min (m - 1) ⌊(m : ℝ) * y⌋₊) :
    |x - y| ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set a := min (m - 1) ⌊(m : ℝ) * x⌋₊
  have hbound : ∀ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 → min (m - 1) ⌊(m : ℝ) * z⌋₊ = a →
      (a : ℝ) ≤ (m : ℝ) * z ∧ (m : ℝ) * z ≤ (a : ℝ) + 1 := by
    intro z hz hmin
    have hnn : 0 ≤ (m : ℝ) * z := mul_nonneg hm_pos.le hz.1
    by_cases hlt : ⌊(m : ℝ) * z⌋₊ < m - 1
    · have ha : a = ⌊(m : ℝ) * z⌋₊ := by rw [← hmin]; exact min_eq_right (le_of_lt hlt)
      rw [ha]
      exact ⟨Nat.floor_le hnn, (Nat.lt_floor_add_one _).le⟩
    · have ha : a = m - 1 := by rw [← hmin]; exact min_eq_left (by omega)
      rw [ha]
      have hfl : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) * z := by
        have h1 : m - 1 ≤ ⌊(m : ℝ) * z⌋₊ := by omega
        exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le hnn)
      have hle : (m : ℝ) * z ≤ ((m - 1 : ℕ) : ℝ) + 1 := by
        have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          rw [Nat.cast_sub hm, Nat.cast_one]; ring
        rw [hcast]
        nlinarith [hz.2]
      exact ⟨hfl, hle⟩
  obtain ⟨hx1, hx2⟩ := hbound x hx rfl
  obtain ⟨hy1, hy2⟩ := hbound y hy heq.symm
  rw [abs_le, ← neg_div, div_le_iff₀ hm_pos, le_div_iff₀ hm_pos]
  constructor <;> linarith

theorem mstLen_unitCube3_le {n : ℕ} (hn : 1 ≤ n) (P : Fin n → Point3)
    (hP : ∀ i, P i ∈ unitCube3) :
    mstLen P ≤ 26 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  set m : ℕ := Nat.ceil ((n : ℝ) ^ (1 / 3 : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h13_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have h13_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hm_ge : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_ge1 : 1 ≤ m := by
    have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le h13_pos hm_ge
    exact Nat.pos_of_ne_zero (by exact_mod_cast this.ne')
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hlt := Nat.ceil_lt_add_one h13_pos.le
    linarith
  let bx : Fin n → ℕ := fun i => min (m - 1) ⌊(m : ℝ) * (P i 0)⌋₊
  let by_ : Fin n → ℕ := fun i => min (m - 1) ⌊(m : ℝ) * (P i 1)⌋₊
  let col : Fin n → ℕ := fun i => bx i * m + by_ i
  let key : Fin n → ℝ := fun i => 2 * (col i : ℝ) + P i 2
  have hcol_lt : ∀ i, col i < m * m := by
    intro i
    have h1 : bx i < m := lt_of_le_of_lt (min_le_left _ _) (by omega)
    have h2 : by_ i < m := lt_of_le_of_lt (min_le_left _ _) (by omega)
    dsimp only [col]
    nlinarith
  have hkey_bd : ∀ i, 0 ≤ key i ∧ key i ≤ 2 * ((m * m : ℕ) : ℝ) := by
    intro i
    have hz := hP i 2
    have hlt : (col i : ℝ) + 1 ≤ ((m * m : ℕ) : ℝ) := by exact_mod_cast hcol_lt i
    dsimp only [key]
    constructor
    · linarith [hz.1, Nat.cast_nonneg (α := ℝ) (col i)]
    · linarith [hz.2]
  let σ : Equiv.Perm (Fin n) := Tuple.sort key
  have hmono : Monotone (key ∘ σ) := Tuple.monotone_sort key
  have hstep : ∀ k : Fin (n - 1),
      dist (P (σ ⟨k.1, by omega⟩)) (P (σ ⟨k.1 + 1, by omega⟩)) ≤
        2 / (m : ℝ) + 3 * (key (σ ⟨k.1 + 1, by omega⟩) - key (σ ⟨k.1, by omega⟩)) := by
    intro k
    set u := σ ⟨k.1, by omega⟩
    set v := σ ⟨k.1 + 1, by omega⟩
    have hkle : key u ≤ key v := hmono (show (⟨k.1, by omega⟩ : Fin n) ≤ ⟨k.1 + 1, by omega⟩ from by
      simp [Fin.le_def])
    have hu0 := hP u 0; have hu1 := hP u 1; have hu2 := hP u 2
    have hv0 := hP v 0; have hv1 := hP v 1; have hv2 := hP v 2
    have hdist := dist_le_sum_abs_point3 (P u) (P v)
    by_cases hcol_eq : col u = col v
    · have hbx_eq : bx u = bx v := by
        have hb1 : by_ u < m := lt_of_le_of_lt (min_le_left _ _) (by omega)
        have hb2 : by_ v < m := lt_of_le_of_lt (min_le_left _ _) (by omega)
        dsimp only [col] at hcol_eq
        nlinarith
      have hby_eq : by_ u = by_ v := by
        dsimp only [col] at hcol_eq; rw [hbx_eq] at hcol_eq; omega
      have hdx : |P u 0 - P v 0| ≤ 1 / (m : ℝ) := bucket_diff_le hm_ge1 hu0 hv0 hbx_eq
      have hdy : |P u 1 - P v 1| ≤ 1 / (m : ℝ) := bucket_diff_le hm_ge1 hu1 hv1 hby_eq
      have hkdiff : key v - key u = P v 2 - P u 2 := by dsimp only [key]; rw [hcol_eq]; ring
      have hdz : |P u 2 - P v 2| = key v - key u := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hkle, hkdiff]), hkdiff]
      have h2m : 1 / (m : ℝ) + 1 / (m : ℝ) = 2 / (m : ℝ) := by ring
      linarith
    · have hcol_lt' : col u + 1 ≤ col v := by
        by_contra hnot
        have hgt : col v + 1 ≤ col u := by omega
        have hgtR : (col v : ℝ) + 1 ≤ (col u : ℝ) := by exact_mod_cast hgt
        dsimp only [key] at hkle
        linarith [hu2.1, hv2.2]
      have hcol_R : (col u : ℝ) + 1 ≤ (col v : ℝ) := by exact_mod_cast hcol_lt'
      have hkdiff_ge1 : 1 ≤ key v - key u := by dsimp only [key]; linarith [hu2.2, hv2.1]
      have hdx : |P u 0 - P v 0| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu0.1, hu0.2, hv0.1, hv0.2]
      have hdy : |P u 1 - P v 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu1.1, hu1.2, hv1.1, hv1.2]
      have hdz : |P u 2 - P v 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu2.1, hu2.2, hv2.1, hv2.2]
      have h2m : 0 ≤ 2 / (m : ℝ) := by positivity
      linarith
  have htree : mstLen P ≤ ∑ k : Fin (n - 1), dist (P (σ ⟨k.1, by omega⟩)) (P (σ ⟨k.1 + 1, by omega⟩)) := by
    rw [← treeLength_permPathGraph P σ]
    exact mstLen_le_treeLength P (permPathGraph σ) (permPathGraph_isTree hn σ)
  have htele : ∀ r : ℕ, (hr : r ≤ n - 1) →
      (∑ k : Fin r, (key (σ ⟨k.1 + 1, by omega⟩) - key (σ ⟨k.1, by omega⟩))) =
        key (σ ⟨r, by omega⟩) - key (σ ⟨0, by omega⟩) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      ring
  have hsum_le :
      (∑ k : Fin (n - 1), dist (P (σ ⟨k.1, by omega⟩)) (P (σ ⟨k.1 + 1, by omega⟩))) ≤
      2 * (n : ℝ) / (m : ℝ) + 6 * ((m : ℝ) ^ 2) := by
    calc (∑ k : Fin (n - 1), dist (P (σ ⟨k.1, by omega⟩)) (P (σ ⟨k.1 + 1, by omega⟩)))
        ≤ ∑ k : Fin (n - 1), (2 / (m : ℝ) + 3 * (key (σ ⟨k.1 + 1, by omega⟩) - key (σ ⟨k.1, by omega⟩))) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = ((n - 1 : ℕ) : ℝ) * (2 / (m : ℝ)) +
          3 * ∑ k : Fin (n - 1), (key (σ ⟨k.1 + 1, by omega⟩) - key (σ ⟨k.1, by omega⟩)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
      _ = ((n - 1 : ℕ) : ℝ) * (2 / (m : ℝ)) +
          3 * (key (σ ⟨n - 1, by omega⟩) - key (σ ⟨0, by omega⟩)) := by
          rw [htele (n - 1) le_rfl]
      _ ≤ (n : ℝ) * (2 / (m : ℝ)) + 3 * (2 * ((m * m : ℕ) : ℝ)) := by
          have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
          have h1 : ((n - 1 : ℕ) : ℝ) * (2 / (m : ℝ)) ≤ (n : ℝ) * (2 / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hn1 (by positivity)
          have h2 : key (σ ⟨n - 1, by omega⟩) - key (σ ⟨0, by omega⟩) ≤ 2 * ((m * m : ℕ) : ℝ) := by
            linarith [(hkey_bd (σ ⟨n - 1, by omega⟩)).2, (hkey_bd (σ ⟨0, by omega⟩)).1]
          linarith
      _ = 2 * (n : ℝ) / (m : ℝ) + 6 * ((m : ℝ) ^ 2) := by
          push_cast; ring
  have hn23 : (n : ℝ) / (m : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [div_le_iff₀ hm_pos]
    have hmul : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith [Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)]
  have hm2 : (m : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hsq : (m : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hm_pos.le hm_le 2
    have hrpow : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    nlinarith [sq_nonneg (m : ℝ), hsq, hrpow]
  have hfinal : 2 * (n : ℝ) / (m : ℝ) + 6 * ((m : ℝ) ^ 2) ≤ 26 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have : 2 * (n : ℝ) / (m : ℝ) = 2 * ((n : ℝ) / (m : ℝ)) := by ring
    linarith
  exact le_trans htree (le_trans hsum_le hfinal)

theorem mstLen_continuous (n : ℕ) (hn : 1 ≤ n) :
    Continuous (fun P : Fin n → Point3 => mstLen P) := by
  let trees : Finset (SimpleGraph (Fin n)) := Finset.univ.filter SimpleGraph.IsTree
  have htrees_ne : trees.Nonempty :=
    ⟨SimpleGraph.pathGraph n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.isTree_pathGraph.mpr (by omega)⟩⟩
  have heq : (fun P : Fin n → Point3 => mstLen P) =
      fun P => trees.inf' htrees_ne (fun T => treeLength T P) := by
    funext P
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro T hT
      exact mstLen_le_treeLength P T (Finset.mem_filter.mp hT).2
    · refine le_csInf (mstSet_nonempty hn P) ?_
      rintro _ ⟨T, hT, rfl⟩
      exact Finset.inf'_le (fun T => treeLength T P) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
  rw [heq]
  have hcont_inf : ∀ (S : Finset (SimpleGraph (Fin n))) (hS : S.Nonempty),
      Continuous (fun P : Fin n → Point3 => S.inf' hS (fun G => treeLength G P)) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro h; exact absurd h (by simp)
    · intro T S' _ ih _
      have hcont_sum : ∀ (s : Finset (Fin n)) (f : Fin n → (Fin n → Point3) → ℝ),
          (∀ a ∈ s, Continuous (f a)) → Continuous (fun P => ∑ a ∈ s, f a P) := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a t ha iht =>
          have hfun : (fun P => ∑ x ∈ insert a t, f x P) = fun P => f a P + ∑ x ∈ t, f x P := by
            ext P; exact Finset.sum_insert ha
          rw [hfun]
          exact (hf a (Finset.mem_insert_self a t)).add (iht fun x hx => hf x (Finset.mem_insert_of_mem hx))
      have hT_cont : Continuous (fun P : Fin n → Point3 => treeLength T P) := by
        unfold treeLength
        refine continuous_const.mul (hcont_sum Finset.univ _ fun u _ => hcont_sum Finset.univ _ fun v _ => ?_)
        by_cases h : T.Adj u v <;> simp only [h, ↓reduceIte]
        · exact (continuous_apply u).dist (continuous_apply v)
        · exact continuous_const
      by_cases hS' : S'.Nonempty
      · have hinf : (fun P : Fin n → Point3 => (insert T S').inf' (Finset.insert_nonempty T S') (fun G => treeLength G P)) =
            fun P => min (treeLength T P) (S'.inf' hS' (fun G => treeLength G P)) := by
          funext P; exact Finset.inf'_insert hS' _
        rw [hinf]
        exact hT_cont.min (ih hS')
      · have hS'_empty : S' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS'
        subst hS'_empty
        simpa using hT_cont
  exact hcont_inf trees htrees_ne

theorem tendsto_integral_mstLen_div
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Point3)
    (hmeas : ∀ k, Measurable (X k))
    (hunif : ∀ k, Measure.map (X k) μ = volume.restrict unitCube3)
    (c : ℝ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => mstLen (fun i : Fin n => X i.1 ω) / (n : ℝ) ^ (2 / 3 : ℝ))
      atTop (nhds c)) :
    Tendsto
      (fun n : ℕ => ∫ ω, mstLen (fun i : Fin n => X i.1 ω) / (n : ℝ) ^ (2 / 3 : ℝ) ∂μ)
      atTop (nhds c) := by
  have hae_cube : ∀ᵐ ω ∂μ, ∀ k : ℕ, X k ω ∈ unitCube3 := by
    rw [ae_all_iff]
    intro k
    have hcube_meas : MeasurableSet unitCube3 := by
      have : unitCube3 = ⋂ i : Fin 3, (fun x : Point3 => x i) ⁻¹' Icc (0 : ℝ) 1 := by
        ext x; simp [unitCube3]
      rw [this]
      exact MeasurableSet.iInter fun i =>
        measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable
    have hzero : μ {ω | X k ω ∉ unitCube3} = 0 := by
      have hpre : {ω | X k ω ∉ unitCube3} = X k ⁻¹' unitCube3ᶜ := rfl
      rw [hpre, ← Measure.map_apply (hmeas k) hcube_meas.compl, hunif k,
        Measure.restrict_apply hcube_meas.compl, Set.compl_inter_self, measure_empty]
    exact ae_iff.mpr hzero
  have hbound : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      ‖mstLen (fun i : Fin n => X i.1 ω) / (n : ℝ) ^ (2 / 3 : ℝ)‖ ≤ (26 : ℝ) := by
    intro n
    filter_upwards [hae_cube] with ω hω
    by_cases hn : n = 0
    · subst hn; simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hden_pos : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      have hnn : 0 ≤ mstLen (fun i : Fin n => X i.1 ω) / (n : ℝ) ^ (2 / 3 : ℝ) :=
        div_nonneg (mstLen_nonneg _) hden_pos.le
      rw [Real.norm_of_nonneg hnn, div_le_iff₀ hden_pos]
      exact mstLen_unitCube3_le hn1 _ (fun i => hω i.1)
  have hmeas_fn : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => mstLen (fun i : Fin n => X i.1 ω) / (n : ℝ) ^ (2 / 3 : ℝ)) μ := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp; exact aestronglyMeasurable_const
    · have hcont := mstLen_continuous n (Nat.pos_of_ne_zero hn)
      have hX : Measurable (fun ω => fun i : Fin n => X i.1 ω) :=
        measurable_pi_iff.mpr fun i => hmeas i.1
      exact ((hcont.measurable.comp hX).div_const _).aestronglyMeasurable
  have hdom := tendsto_integral_of_dominated_convergence (fun _ : Ω => (26 : ℝ))
    hmeas_fn (integrable_const (26 : ℝ)) hbound hlim
  simpa using hdom

end Poisson109b
