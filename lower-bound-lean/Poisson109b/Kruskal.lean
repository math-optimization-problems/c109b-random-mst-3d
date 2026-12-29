module

public import Poisson109b.GridBound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace Poisson109b

open MeasureTheory Set Filter Finset
open scoped Classical ENNReal

def geoGraph {n : ℕ} (P : Fin n → Point3) (r : ℝ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ dist (P i) (P j) ≤ r
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def compCount {n : ℕ} (P : Fin n → Point3) (r : ℝ) : ℕ :=
  Fintype.card (geoGraph P r).ConnectedComponent

def threshSubgraph {n : ℕ} (T : SimpleGraph (Fin n)) (P : Fin n → Point3) (r : ℝ) :
    SimpleGraph (Fin n) where
  Adj i j := T.Adj i j ∧ dist (P i) (P j) ≤ r
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def emptyLune {n : ℕ} (P : Fin n → Point3) (i j : Fin n) : Prop :=
  ∀ k : Fin n, ¬ (dist (P i) (P k) < dist (P i) (P j) ∧ dist (P k) (P j) < dist (P i) (P j))

def no4Bypass {n : ℕ} (P : Fin n → Point3) (i j : Fin n) : Prop :=
  ∀ k l : Fin n, ¬ (dist (P i) (P k) < dist (P i) (P j) ∧
    dist (P k) (P l) < dist (P i) (P j) ∧ dist (P l) (P j) < dist (P i) (P j))

theorem exists_mst {n : ℕ} (hn : 1 ≤ n) (P : Fin n → Point3) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ treeLength T P = mstLen P := by
  let trees : Finset (SimpleGraph (Fin n)) := Finset.univ.filter SimpleGraph.IsTree
  have hne : trees.Nonempty :=
    ⟨SimpleGraph.pathGraph n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.isTree_pathGraph.mpr (by omega)⟩⟩
  obtain ⟨T, hTmem, hTmin⟩ := Finset.exists_min_image trees (fun G => treeLength G P) hne
  have hT : T.IsTree := (Finset.mem_filter.mp hTmem).2
  refine ⟨T, hT, le_antisymm ?_ (mstLen_le_treeLength P T hT)⟩
  refine le_csInf (mstSet_nonempty hn P) ?_
  rintro _ ⟨G, hG, rfl⟩
  exact hTmin G (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩)

lemma treeLength_eq_sum_edgeFinset {m : ℕ} (T : SimpleGraph (Fin m)) (P : Fin m → Point3) :
    treeLength T P = ∑ e ∈ T.edgeFinset, Sym2.lift ⟨fun u v => dist (P u) (P v), fun _ _ => dist_comm _ _⟩ e := by
  unfold treeLength
  let f : Sym2 (Fin m) → ℝ := Sym2.lift ⟨fun u v => dist (P u) (P v), fun u v => dist_comm _ _⟩
  have h2 : ∑ e ∈ T.edgeFinset, (2 : ℝ) * f e =
      ∑ u : Fin m, ∑ v : Fin m, if T.Adj u v then dist (P u) (P v) else 0 := by
    let adjPairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p => T.Adj p.1 p.2
    have hpair_sum : (∑ u : Fin m, ∑ v : Fin m, if T.Adj u v then dist (P u) (P v) else 0) =
        ∑ p ∈ adjPairs, dist (P p.1) (P p.2) := by
      rw [← Fintype.sum_prod_type (f := fun p : Fin m × Fin m => if T.Adj p.1 p.2 then dist (P p.1) (P p.2) else 0)]
      change (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)), if T.Adj p.1 p.2 then dist (P p.1) (P p.2) else 0) = _
      rw [Finset.sum_filter]
    rw [hpair_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := adjPairs) (t := T.edgeFinset)
      (g := fun p : Fin m × Fin m => s(p.1, p.2))
      (fun p hp => T.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2)
      (fun p => dist (P p.1) (P p.2))
    rw [← hfib]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : T.Adj u v := T.mem_edgeFinset.mp he
      have hne : (u, v) ≠ (v, u) := fun h => huv.ne (congrArg Prod.fst h)
      have hfilt : (adjPairs.filter fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨x, y⟩
        simp only [adjPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hxy⟩; exact hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfilt, Finset.sum_pair hne]
      simp only [f, Sym2.lift_mk]
      rw [dist_comm (P v) (P u)]; ring
  rw [← Finset.mul_sum] at h2
  change ((1 : ℝ) / ((1 : ℝ) + (1 : ℝ))) * _ = ∑ e ∈ T.edgeFinset, f e
  rw [← h2]; ring

private lemma acyclic_not_reachable_deleteEdge {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {u v : Fin n} (huv : G.Adj u v) : ¬ (G.deleteEdges {s(u, v)}).Reachable u v := by
  have hbr : G.IsBridge s(u, v) :=
    (SimpleGraph.isBridge_iff_forall_cycle_notMem (G.mem_edgeSet.mpr huv)).mpr
      fun _ p hp => absurd hp (hG p)
  exact SimpleGraph.isBridge_iff.mp hbr

private lemma natCard_edgeSet_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    Nat.card G.edgeSet = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe), Fintype.card_coe]

private lemma tree_deleteEdge_reachable_or {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {u v : Fin n} (x : Fin n) :
    (T.deleteEdges {s(u, v)}).Reachable u x ∨ (T.deleteEdges {s(u, v)}).Reachable v x := by
  let H := T.deleteEdges {s(u, v)}
  obtain ⟨p⟩ := hT.connected u x
  have hwalk : ∀ {a b : Fin n} (q : T.Walk a b), (H.Reachable u a ∨ H.Reachable v a) →
      H.Reachable u b ∨ H.Reachable v b := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x0 y0 z0 hxy q' ihq =>
      intro hx0
      apply ihq
      by_cases heq : s(x0, y0) = s(u, v)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2]; exact Or.inr (SimpleGraph.Reachable.refl v)
        · rw [h2]; exact Or.inl (SimpleGraph.Reachable.refl u)
      · have hadjH : H.Adj x0 y0 := ⟨hxy, by simp [heq]⟩
        exact hx0.imp (fun h => h.trans hadjH.reachable) (fun h => h.trans hadjH.reachable)
  exact hwalk p (Or.inl (SimpleGraph.Reachable.refl u))

lemma tree_edge_swap {n : ℕ} {P : Fin n → Point3} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {u v a b : Fin n} (huv : T.Adj u v)
    (ha : (T.deleteEdges {s(u, v)}).Reachable u a)
    (hb : (T.deleteEdges {s(u, v)}).Reachable v b) :
    ∃ T' : SimpleGraph (Fin n), T'.IsTree ∧
      treeLength T' P + dist (P u) (P v) = treeLength T P + dist (P a) (P b) := by
  by_cases hsame : s(a, b) = s(u, v)
  · refine ⟨T, hT, ?_⟩
    rw [Sym2.eq_iff] at hsame
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
  let H := T.deleteEdges {s(u, v)}
  have hnot_uv : ¬ H.Reachable u v := acyclic_not_reachable_deleteEdge hT.isAcyclic huv
  have hnot_ab : ¬ H.Reachable a b := fun hr => hnot_uv ((ha.trans hr).trans hb.symm)
  have hab_ne : a ≠ b := fun h => hnot_ab (h ▸ SimpleGraph.Reachable.refl a)
  have hnot_adj : ¬ T.Adj a b := fun hadj =>
    hnot_ab (SimpleGraph.Adj.reachable ⟨hadj, by simp [hsame]⟩)
  let T' : SimpleGraph (Fin n) := H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  have hT'_adj : ∀ x y, T'.Adj x y ↔ H.Adj x y ∨ s(x, y) = s(a, b) := by
    intro x y
    simp only [T', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨h, _⟩); exact Or.inl h; exact Or.inr h
    · rintro (h | h); exact Or.inl h
      right; refine ⟨h, ?_⟩
      intro hxy; subst hxy
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab_ne (h1.symm.trans h2)
      · exact hab_ne (h2.symm.trans h1)
  have hconn : T'.Connected := by
    have : Nonempty (Fin n) := hT.connected.nonempty
    refine ⟨fun x y => ?_⟩
    have hH_le : H ≤ T' := le_sup_left
    have hab_T' : T'.Adj a b := (hT'_adj a b).mpr (Or.inr rfl)
    have huv_T' : T'.Reachable u v :=
      ((SimpleGraph.Reachable.mono hH_le ha).trans hab_T'.reachable).trans
        (SimpleGraph.Reachable.mono hH_le hb).symm
    have hreach_u : ∀ w : Fin n, T'.Reachable u w := by
      intro w
      rcases tree_deleteEdge_reachable_or hT w with hu | hv
      · exact SimpleGraph.Reachable.mono hH_le hu
      · exact huv_T'.trans (SimpleGraph.Reachable.mono hH_le hv)
    exact (hreach_u x).symm.trans (hreach_u y)
  have hedge : T'.edgeFinset = insert s(a, b) (T.edgeFinset.erase s(u, v)) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_erase,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet,
        hT'_adj, SimpleGraph.deleteEdges_adj]
      simp only [Set.mem_singleton_iff]
      tauto
  have hcard_eq : T'.edgeFinset.card = T.edgeFinset.card := by
    rw [hedge, Finset.card_insert_of_notMem, Finset.card_erase_of_mem (T.mem_edgeFinset.mpr huv)]
    · have hpos : 0 < T.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), T.mem_edgeFinset.mpr huv⟩
      omega
    · simp only [Finset.mem_erase, SimpleGraph.mem_edgeFinset, not_and]
      intro _; exact hnot_adj
  have hT'_tree : T'.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hnat_eq : Nat.card T'.edgeSet = Nat.card T.edgeSet := by
      rw [natCard_edgeSet_eq T', natCard_edgeSet_eq T]
      convert hcard_eq
    rw [hnat_eq]
    exact (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  refine ⟨T', hT'_tree, ?_⟩
  rw [treeLength_eq_sum_edgeFinset, treeLength_eq_sum_edgeFinset]
  trans (∑ e ∈ insert s(a, b) (T.edgeFinset.erase s(u, v)),
      Sym2.lift ⟨fun x y => dist (P x) (P y), fun _ _ => dist_comm _ _⟩ e + dist (P u) (P v))
  · congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    convert hedge
  · have hnot_mem : s(a, b) ∉ T.edgeFinset.erase s(u, v) := by
      simp only [Finset.mem_erase, SimpleGraph.mem_edgeFinset, not_and]
      intro _; exact hnot_adj
    rw [Finset.sum_insert hnot_mem]
    have hsum_erase := Finset.add_sum_erase T.edgeFinset
      (fun e => Sym2.lift ⟨fun x y => dist (P x) (P y), fun _ _ => dist_comm _ _⟩ e)
      (T.mem_edgeFinset.mpr (T.mem_edgeSet.mpr huv))
    simp only [Sym2.lift_mk] at hsum_erase ⊢
    linarith

theorem mst_cycle_property {n : ℕ} {P : Fin n → Point3} {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) (hmin : treeLength T P = mstLen P)
    {u v : Fin n} (huv : T.Adj u v)
    (k : ℕ) (w : Fin (k + 1) → Fin n) (hw0 : w 0 = u) (hwk : w (Fin.last k) = v) :
    ∃ j : Fin k, dist (P u) (P v) ≤ dist (P (w j.castSucc)) (P (w j.succ)) := by
  by_contra hlt_all
  push Not at hlt_all
  let H := T.deleteEdges {s(u, v)}
  have hnot_uv : ¬ H.Reachable u v := acyclic_not_reachable_deleteEdge hT.isAcyclic huv
  have hreach_start : H.Reachable u (w 0) := by rw [hw0]
  have hnot_end : ¬ H.Reachable u (w (Fin.last k)) := by rw [hwk]; exact hnot_uv
  have hex_cross : ∃ j : Fin k, H.Reachable u (w j.castSucc) ∧ ¬ H.Reachable u (w j.succ) := by
    clear hlt_all hw0 hwk hmin
    induction k with
    | zero => exact absurd hreach_start hnot_end
    | succ m ih =>
      by_cases h1 : H.Reachable u (w (0 : Fin (m + 1)).succ)
      · obtain ⟨j, hj1, hj2⟩ := ih (fun i => w i.succ) h1 hnot_end
        exact ⟨j.succ, hj1, hj2⟩
      · exact ⟨0, hreach_start, h1⟩
  obtain ⟨j, hja, hjb_not⟩ := hex_cross
  have hjb : H.Reachable v (w j.succ) := (tree_deleteEdge_reachable_or hT (w j.succ)).resolve_left hjb_not
  obtain ⟨T', hT', hlen⟩ := tree_edge_swap hT huv hja hjb
  have hge : mstLen P ≤ treeLength T' P := mstLen_le_treeLength P T' hT'
  have hlt := hlt_all j
  linarith

theorem mst_edge_emptyLune {n : ℕ} {P : Fin n → Point3} {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) (hmin : treeLength T P = mstLen P)
    {u v : Fin n} (huv : T.Adj u v) : emptyLune P u v := by
  intro k ⟨h1, h2⟩
  let w : Fin 3 → Fin n := ![u, k, v]
  obtain ⟨j, hj⟩ := mst_cycle_property hT hmin huv 2 w rfl rfl
  fin_cases j
  · simp [w] at hj; linarith
  · simp [w] at hj; linarith

theorem mst_edge_no4Bypass {n : ℕ} {P : Fin n → Point3} {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) (hmin : treeLength T P = mstLen P)
    {u v : Fin n} (huv : T.Adj u v) : no4Bypass P u v := by
  intro k l ⟨h1, h2, h3⟩
  let w : Fin 4 → Fin n := ![u, k, l, v]
  obtain ⟨j, hj⟩ := mst_cycle_property hT hmin huv 3 w rfl rfl
  fin_cases j
  · simp [w] at hj; linarith
  · simp [w] at hj; linarith
  · simp [w] at hj; linarith

theorem compCount_ge_isolated123 {n : ℕ} (P : Fin n → Point3) (r : ℝ) :
    (∑ i : Fin n, if (∀ k : Fin n, k ≠ i → r < dist (P i) (P k)) then (1 : ℝ) else 0) +
    ((1 : ℝ) / 2) * (∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j ∧ dist (P i) (P j) ≤ r ∧
        (∀ k : Fin n, k ≠ i → k ≠ j → r < dist (P i) (P k) ∧ r < dist (P j) (P k))
      then (1 : ℝ) else 0) +
    (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      if i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ dist (P i) (P j) ≤ r ∧ dist (P i) (P l) ≤ r ∧
        (∀ m : Fin n, m ≠ i → m ≠ j → m ≠ l →
          r < dist (P i) (P m) ∧ r < dist (P j) (P m) ∧ r < dist (P l) (P m))
      then (if dist (P j) (P l) ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) else 0) ≤
    (compCount P r : ℝ) := by
  let G := geoGraph P r
  let f1 : Fin n → ℝ := fun i =>
    if (∀ k : Fin n, k ≠ i → r < dist (P i) (P k)) then 1 else 0
  let f2 : Fin n → ℝ := fun i =>
    ((1 : ℝ) / 2) * ∑ j : Fin n,
      if i ≠ j ∧ dist (P i) (P j) ≤ r ∧
        (∀ k : Fin n, k ≠ i → k ≠ j → r < dist (P i) (P k) ∧ r < dist (P j) (P k))
      then 1 else 0
  let f3 : Fin n → ℝ := fun i =>
    ∑ j : Fin n, ∑ l : Fin n,
      if i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ dist (P i) (P j) ≤ r ∧ dist (P i) (P l) ≤ r ∧
        (∀ m : Fin n, m ≠ i → m ≠ j → m ≠ l →
          r < dist (P i) (P m) ∧ r < dist (P j) (P m) ∧ r < dist (P l) (P m))
      then (if dist (P j) (P l) ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) else 0
  have hlhs :
      (∑ i : Fin n, f1 i) + (∑ i : Fin n, f2 i) + (∑ i : Fin n, f3 i) =
      ∑ C : G.ConnectedComponent, ∑ i ∈ Finset.univ.filter (fun v => G.connectedComponentMk v = C),
        (f1 i + f2 i + f3 i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact (Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) (fun v => G.connectedComponentMk v)
      (fun i => f1 i + f2 i + f3 i)).symm
  have hcomp_le_one : ∀ C : G.ConnectedComponent,
      (∑ i ∈ Finset.univ.filter (fun v => G.connectedComponentMk v = C), (f1 i + f2 i + f3 i)) ≤ 1 := by
    intro C
    set S := Finset.univ.filter (fun v : Fin n => G.connectedComponentMk v = C)
    have hmemS : ∀ v, v ∈ S ↔ G.connectedComponentMk v = C := fun v => by simp [S]
    have hreach_iff : ∀ u v, u ∈ S → (v ∈ S ↔ G.Reachable u v) := by
      intro u v hu
      rw [hmemS, ← (hmemS u).mp hu]
      exact ⟨fun h => SimpleGraph.ConnectedComponent.exact h.symm,
             fun h => (SimpleGraph.ConnectedComponent.sound h).symm⟩
    have hf1_only1 : ∀ i ∈ S, f1 i ≠ 0 → S.card = 1 := by
      intro i hi hne
      dsimp only [f1] at hne
      split_ifs at hne with hiso
      · have hSe : S = {i} := by
          ext v; simp only [Finset.mem_singleton]
          constructor
          · intro hv
            have hr := (hreach_iff i v hi).mp hv
            cases hr.some with
            | nil => rfl
            | cons hadj _ =>
              have := hiso _ hadj.1.symm
              linarith [hadj.2]
          · rintro rfl; exact hi
        rw [hSe, Finset.card_singleton]
      · exact absurd rfl hne
    have hf2_only2 : ∀ i ∈ S, f2 i ≠ 0 → S.card = 2 := by
      intro i hi hne
      dsimp only [f2] at hne
      have hsum_ne : ∑ j : Fin n,
          (if i ≠ j ∧ dist (P i) (P j) ≤ r ∧
            (∀ k : Fin n, k ≠ i → k ≠ j → r < dist (P i) (P k) ∧ r < dist (P j) (P k))
          then (1 : ℝ) else 0) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hne; exact hne rfl
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      split_ifs at hj with hpair
      · rcases hpair with ⟨hij, hdij, hiso⟩
        have hSe : S = {i, j} := by
          ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hv
            have hr := (hreach_iff i v hi).mp hv
            have hstay : ∀ {a b : Fin n} (q : G.Walk a b), (a = i ∨ a = j) → (b = i ∨ b = j) := by
              intro a b q
              induction q with
              | nil => exact id
              | @cons x0 y0 z0 hadj q' ih =>
                intro hx0
                apply ih
                by_contra hnot
                push Not at hnot
                have hgt := hiso y0 hnot.1 hnot.2
                rcases hx0 with rfl | rfl <;> linarith [hadj.2]
            exact hstay hr.some (Or.inl rfl)
          · rintro (hv | hv)
            · rw [hv]; exact hi
            · rw [hv]; exact (hreach_iff i j hi).mpr (SimpleGraph.Adj.reachable ⟨hij, hdij⟩)
        rw [hSe, Finset.card_pair hij]
      · exact absurd rfl hj
    have hf3_only3 : ∀ i ∈ S, f3 i ≠ 0 → S.card = 3 := by
      intro i hi hne
      dsimp only [f3] at hne
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      by_cases htri : i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ dist (P i) (P j) ≤ r ∧ dist (P i) (P l) ≤ r ∧
          (∀ m : Fin n, m ≠ i → m ≠ j → m ≠ l →
            r < dist (P i) (P m) ∧ r < dist (P j) (P m) ∧ r < dist (P l) (P m))
      · rcases htri with ⟨hij, hil, hjl, hdij, hdil, hiso⟩
        have hSe : S = {i, j, l} := by
          ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hv
            have hr := (hreach_iff i v hi).mp hv
            have hstay : ∀ {a b : Fin n} (q : G.Walk a b), (a = i ∨ a = j ∨ a = l) → (b = i ∨ b = j ∨ b = l) := by
              intro a b q
              induction q with
              | nil => exact id
              | @cons x0 y0 z0 hadj q' ih =>
                intro hx0
                apply ih
                by_contra hnot
                push Not at hnot
                have hgt := hiso y0 hnot.1 hnot.2.1 hnot.2.2
                rcases hx0 with rfl | rfl | rfl <;> linarith [hadj.2]
            exact hstay hr.some (Or.inl rfl)
          · rintro (hv | hv | hv)
            · rw [hv]; exact hi
            · rw [hv]; exact (hreach_iff i j hi).mpr (SimpleGraph.Adj.reachable ⟨hij, hdij⟩)
            · rw [hv]; exact (hreach_iff i l hi).mpr (SimpleGraph.Adj.reachable ⟨hil, hdil⟩)
        rw [hSe, Finset.card_insert_of_notMem (by simp [hij, hil]), Finset.card_pair hjl]
      · simp [htri] at hl
    by_cases hc1 : S.card = 1
    · obtain ⟨a, hS1⟩ := Finset.card_eq_one.mp hc1
      rw [hS1, Finset.sum_singleton]
      have h20 : f2 a = 0 := by by_contra h; have := hf2_only2 a (by rw [hS1]; simp) h; omega
      have h30 : f3 a = 0 := by by_contra h; have := hf3_only3 a (by rw [hS1]; simp) h; omega
      rw [h20, h30, add_zero, add_zero]
      dsimp only [f1]; split_ifs <;> norm_num
    · by_cases hc2 : S.card = 2
      · obtain ⟨a, b, hab, hS2⟩ := Finset.card_eq_two.mp hc2
        have h1a : f1 a = 0 := by by_contra h; have := hf1_only1 a (by rw [hS2]; simp) h; omega
        have h1b : f1 b = 0 := by by_contra h; have := hf1_only1 b (by rw [hS2]; simp) h; omega
        have h3a : f3 a = 0 := by by_contra h; have := hf3_only3 a (by rw [hS2]; simp) h; omega
        have h3b : f3 b = 0 := by by_contra h; have := hf3_only3 b (by rw [hS2]; simp) h; omega
        rw [hS2, Finset.sum_pair hab, h1a, h1b, h3a, h3b]
        have hf2_le : ∀ x ∈ ({a, b} : Finset (Fin n)), f2 x ≤ 1 / 2 := by
          intro x hx
          dsimp only [f2]
          have hsub : ∑ j : Fin n,
              (if x ≠ j ∧ dist (P x) (P j) ≤ r ∧
                (∀ k : Fin n, k ≠ x → k ≠ j → r < dist (P x) (P k) ∧ r < dist (P j) (P k))
              then (1 : ℝ) else 0) ≤ 1 := by
            have honly : ∀ j : Fin n,
                (if x ≠ j ∧ dist (P x) (P j) ≤ r ∧
                  (∀ k : Fin n, k ≠ x → k ≠ j → r < dist (P x) (P k) ∧ r < dist (P j) (P k))
                then (1 : ℝ) else 0) ≠ 0 → j = if x = a then b else a := by
              intro j hj
              split_ifs at hj with hcond
              · have hjS : j ∈ ({a, b} : Finset (Fin n)) := by
                  rw [← hS2]
                  exact (hreach_iff x j (by rwa [hS2])).mpr (SimpleGraph.Adj.reachable ⟨hcond.1, hcond.2.1⟩)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx hjS
                rcases hx with rfl | rfl <;> rcases hjS with rfl | rfl <;> simp_all
              · exact absurd rfl hj
            rw [Finset.sum_eq_single (if x = a then b else a)]
            · split_ifs <;> norm_num
            · intro j _ hne; by_contra h0; exact hne (honly j h0)
            · intro h; exact absurd (Finset.mem_univ _) h
          linarith
        linarith [hf2_le a (by simp), hf2_le b (by simp)]
      · by_cases hc3 : S.card = 3
        · obtain ⟨a, b, c, hab, hac, hbc, hS3⟩ := Finset.card_eq_three.mp hc3
          have hmem : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x = c := fun x => by rw [hS3]; simp
          have h10 : ∀ x ∈ S, f1 x = 0 := fun x hx => by
            by_contra h; have := hf1_only1 x hx h; omega
          have h20 : ∀ x ∈ S, f2 x = 0 := fun x hx => by
            by_contra h; have := hf2_only2 x hx h; omega
          have hsum3 : (∑ i ∈ S, (f1 i + f2 i + f3 i)) = f3 a + f3 b + f3 c := by
            have hcongr : ∑ i ∈ S, (f1 i + f2 i + f3 i) = ∑ i ∈ S, f3 i :=
              Finset.sum_congr rfl fun i hi => by rw [h10 i hi, h20 i hi]; ring
            rw [hcongr, hS3, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring
          rw [hsum3]
          have hf3_bound : ∀ x y z : Fin n, x ∈ S → y ∈ S → z ∈ S → x ≠ y → x ≠ z → y ≠ z →
              f3 x ≤ if dist (P x) (P y) ≤ r ∧ dist (P x) (P z) ≤ r then
                (if dist (P y) (P z) ≤ r then (1 : ℝ) / 3 else 1) else 0 := by
            intro x y z hx hy hz hxy hxz hyz
            dsimp only [f3]
            have hsupp : ∀ j l : Fin n,
                (if x ≠ j ∧ x ≠ l ∧ j ≠ l ∧ dist (P x) (P j) ≤ r ∧ dist (P x) (P l) ≤ r ∧
                  (∀ m : Fin n, m ≠ x → m ≠ j → m ≠ l →
                    r < dist (P x) (P m) ∧ r < dist (P j) (P m) ∧ r < dist (P l) (P m))
                then (if dist (P j) (P l) ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) else 0) ≠ 0 →
                (j = y ∧ l = z) ∨ (j = z ∧ l = y) := by
              intro j l hne
              by_cases hcond : x ≠ j ∧ x ≠ l ∧ j ≠ l ∧ dist (P x) (P j) ≤ r ∧ dist (P x) (P l) ≤ r ∧
                  (∀ m : Fin n, m ≠ x → m ≠ j → m ≠ l →
                    r < dist (P x) (P m) ∧ r < dist (P j) (P m) ∧ r < dist (P l) (P m))
              · have hjS : j ∈ S := (hreach_iff x j hx).mpr (SimpleGraph.Adj.reachable ⟨hcond.1, hcond.2.2.2.1⟩)
                have hlS : l ∈ S := (hreach_iff x l hx).mpr (SimpleGraph.Adj.reachable ⟨hcond.2.1, hcond.2.2.2.2.1⟩)
                have hSxyz : S = {x, y, z} := by
                  have hsub : ({x, y, z} : Finset (Fin n)) ⊆ S := by
                    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                    rcases hw with rfl | rfl | rfl <;> assumption
                  have hcard : ({x, y, z} : Finset (Fin n)).card = 3 := by
                    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
                  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
                rw [hSxyz] at hjS hlS
                simp only [Finset.mem_insert, Finset.mem_singleton] at hjS hlS
                rcases hjS with rfl | rfl | rfl
                · exact absurd rfl hcond.1
                · rcases hlS with rfl | rfl | rfl
                  · exact absurd rfl hcond.2.1
                  · exact absurd rfl hcond.2.2.1
                  · exact Or.inl ⟨rfl, rfl⟩
                · rcases hlS with rfl | rfl | rfl
                  · exact absurd rfl hcond.2.1
                  · exact Or.inr ⟨rfl, rfl⟩
                  · exact absurd rfl hcond.2.2.1
              · simp [hcond] at hne
            have hcollapse :
                (∑ j : Fin n, ∑ l : Fin n,
                  if x ≠ j ∧ x ≠ l ∧ j ≠ l ∧ dist (P x) (P j) ≤ r ∧ dist (P x) (P l) ≤ r ∧
                    (∀ m : Fin n, m ≠ x → m ≠ j → m ≠ l →
                      r < dist (P x) (P m) ∧ r < dist (P j) (P m) ∧ r < dist (P l) (P m))
                  then (if dist (P j) (P l) ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) else 0) =
                (if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ dist (P x) (P y) ≤ r ∧ dist (P x) (P z) ≤ r ∧
                  (∀ m : Fin n, m ≠ x → m ≠ y → m ≠ z →
                    r < dist (P x) (P m) ∧ r < dist (P y) (P m) ∧ r < dist (P z) (P m))
                then (if dist (P y) (P z) ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) else 0) +
                (if x ≠ z ∧ x ≠ y ∧ z ≠ y ∧ dist (P x) (P z) ≤ r ∧ dist (P x) (P y) ≤ r ∧
                  (∀ m : Fin n, m ≠ x → m ≠ z → m ≠ y →
                    r < dist (P x) (P m) ∧ r < dist (P z) (P m) ∧ r < dist (P y) (P m))
                then (if dist (P z) (P y) ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) else 0) := by
              rw [← Fintype.sum_prod_type (f := fun p : Fin n × Fin n =>
                if x ≠ p.1 ∧ x ≠ p.2 ∧ p.1 ≠ p.2 ∧ dist (P x) (P p.1) ≤ r ∧ dist (P x) (P p.2) ≤ r ∧
                  (∀ m : Fin n, m ≠ x → m ≠ p.1 → m ≠ p.2 →
                    r < dist (P x) (P m) ∧ r < dist (P p.1) (P m) ∧ r < dist (P p.2) (P m))
                then (if dist (P p.1) (P p.2) ≤ r then (1 : ℝ) / 6 else (1 : ℝ) / 2) else 0)]
              rw [← Finset.sum_subset (Finset.subset_univ ({(y, z), (z, y)} : Finset (Fin n × Fin n)))]
              · rw [Finset.sum_pair (by intro h; exact hyz (congrArg Prod.fst h))]
              · intro p _ hnot
                simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, not_or] at hnot
                by_contra h0
                rcases hsupp p.1 p.2 h0 with h | h
                · exact hnot.1 h
                · exact hnot.2 h
            rw [hcollapse, dist_comm (P z) (P y)]
            by_cases hboth : dist (P x) (P y) ≤ r ∧ dist (P x) (P z) ≤ r
            · simp only [hboth, true_and, and_true, ↓reduceIte]
              split_ifs <;> norm_num
            · have hf1 : ¬ (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ dist (P x) (P y) ≤ r ∧ dist (P x) (P z) ≤ r ∧
                  (∀ m : Fin n, m ≠ x → m ≠ y → m ≠ z →
                    r < dist (P x) (P m) ∧ r < dist (P y) (P m) ∧ r < dist (P z) (P m))) :=
                fun h => hboth ⟨h.2.2.2.1, h.2.2.2.2.1⟩
              have hf2 : ¬ (x ≠ z ∧ x ≠ y ∧ z ≠ y ∧ dist (P x) (P z) ≤ r ∧ dist (P x) (P y) ≤ r ∧
                  (∀ m : Fin n, m ≠ x → m ≠ z → m ≠ y →
                    r < dist (P x) (P m) ∧ r < dist (P z) (P m) ∧ r < dist (P y) (P m))) :=
                fun h => hboth ⟨h.2.2.2.2.1, h.2.2.2.1⟩
              simp only [hboth, hf1, hf2, ↓reduceIte, add_zero, le_refl]
          have haS : a ∈ S := (hmem a).mpr (Or.inl rfl)
          have hbS : b ∈ S := (hmem b).mpr (Or.inr (Or.inl rfl))
          have hcS : c ∈ S := (hmem c).mpr (Or.inr (Or.inr rfl))
          have hfa := hf3_bound a b c haS hbS hcS hab hac hbc
          have hfb := hf3_bound b a c hbS haS hcS hab.symm hbc hac
          have hfc := hf3_bound c a b hcS haS hbS hac.symm hbc.symm hab
          rw [dist_comm (P b) (P a)] at hfb
          rw [dist_comm (P c) (P a), dist_comm (P c) (P b)] at hfc
          by_cases hab_le : dist (P a) (P b) ≤ r <;>
          by_cases hac_le : dist (P a) (P c) ≤ r <;>
          by_cases hbc_le : dist (P b) (P c) ≤ r <;>
            simp [hab_le, hac_le, hbc_le] at hfa hfb hfc <;> linarith
        ·
          have hzero : ∀ x ∈ S, f1 x + f2 x + f3 x = 0 := by
            intro x hx
            have h1 : f1 x = 0 := by by_contra h; exact hc1 (hf1_only1 x hx h)
            have h2 : f2 x = 0 := by by_contra h; exact hc2 (hf2_only2 x hx h)
            have h3 : f3 x = 0 := by by_contra h; exact hc3 (hf3_only3 x hx h)
            rw [h1, h2, h3]; ring
          rw [Finset.sum_eq_zero hzero]
          norm_num
  have hsum_le :
      (∑ i : Fin n, f1 i) + (∑ i : Fin n, f2 i) + (∑ i : Fin n, f3 i) ≤ (compCount P r : ℝ) := by
    rw [hlhs]
    calc (∑ C : G.ConnectedComponent, ∑ i ∈ Finset.univ.filter (fun v => G.connectedComponentMk v = C),
            (f1 i + f2 i + f3 i))
        ≤ ∑ _C : G.ConnectedComponent, (1 : ℝ) := Finset.sum_le_sum fun C _ => hcomp_le_one C
      _ = (compCount P r : ℝ) := by
          unfold compCount; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; rfl
  have hf2_pull : (∑ i : Fin n, f2 i) =
      ((1 : ℝ) / 2) * (∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ dist (P i) (P j) ≤ r ∧
          (∀ k : Fin n, k ≠ i → k ≠ j → r < dist (P i) (P k) ∧ r < dist (P j) (P k))
        then (1 : ℝ) else 0) := by
    dsimp only [f2]; rw [Finset.mul_sum]
  rw [← hf2_pull]
  exact hsum_le

lemma acyclic_card_cc_add_edges {n : ℕ} (H : SimpleGraph (Fin n)) (hH : H.IsAcyclic) :
    Fintype.card H.ConnectedComponent + H.edgeFinset.card = n := by
  suffices ∀ k : ℕ, ∀ G : SimpleGraph (Fin n), G.IsAcyclic → G.edgeFinset.card = k →
      Fintype.card G.ConnectedComponent + k = n from this H.edgeFinset.card H hH rfl
  intro k
  induction k with
  | zero =>
    intro G _ h0
    have hbot : G = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      rw [Finset.card_eq_zero.mp h0] at hmem
      exact Finset.notMem_empty _ hmem
    subst hbot
    have heq : Fintype.card (⊥ : SimpleGraph (Fin n)).ConnectedComponent = Fintype.card (Fin n) := by
      refine Fintype.card_congr ?_
      refine Equiv.ofBijective (fun C : (⊥ : SimpleGraph (Fin n)).ConnectedComponent => C.exists_rep.choose) ⟨?_, ?_⟩
      · intro C1 C2 he
        have h1 : (⊥ : SimpleGraph (Fin n)).connectedComponentMk C1.exists_rep.choose = C1 := C1.exists_rep.choose_spec
        have h2 : (⊥ : SimpleGraph (Fin n)).connectedComponentMk C2.exists_rep.choose = C2 := C2.exists_rep.choose_spec
        rw [← h1, ← h2]
        exact congrArg (⊥ : SimpleGraph (Fin n)).connectedComponentMk he
      · intro v
        refine ⟨(⊥ : SimpleGraph (Fin n)).connectedComponentMk v, ?_⟩
        have hspec := ((⊥ : SimpleGraph (Fin n)).connectedComponentMk v).exists_rep.choose_spec
        have hr := SimpleGraph.ConnectedComponent.exact hspec
        have hrec : ∀ {a b : Fin n}, (⊥ : SimpleGraph (Fin n)).Walk a b → a = b := fun w => by
          cases w with
          | nil => rfl
          | cons hadj _ => exact False.elim hadj
        exact hrec hr.some
    rw [heq, Fintype.card_fin, add_zero]
  | succ m ih =>
    intro G hG hcard
    have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      let G' := G.deleteEdges {s(u, v)}
      have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hG' : G'.IsAcyclic := hG.anti hle
      have hcard' : G'.edgeFinset.card = m := by
        have hsub : G'.edgeFinset = G.edgeFinset.erase s(u, v) := by
          ext e'; simp only [G', SimpleGraph.mem_edgeFinset, Finset.mem_erase, SimpleGraph.edgeSet_deleteEdges,
            Set.mem_sdiff, Set.mem_singleton_iff, and_comm]
        rw [hsub, Finset.card_erase_of_mem he, hcard]; omega
      have hnot_uv : ¬ G'.Reachable u v := acyclic_not_reachable_deleteEdge hG huv
      have hcc_succ : Fintype.card G'.ConnectedComponent = Fintype.card G.ConnectedComponent + 1 := by
        let f : G'.ConnectedComponent → G.ConnectedComponent := SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
        have hsurj : Function.Surjective f := fun C =>
          ⟨G'.connectedComponentMk C.exists_rep.choose, by
            simp only [f, SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.Hom.ofLE_apply]
            exact C.exists_rep.choose_spec⟩
        let Cu : G.ConnectedComponent := G.connectedComponentMk u
        let Cu' : G'.ConnectedComponent := G'.connectedComponentMk u
        let Cv' : G'.ConnectedComponent := G'.connectedComponentMk v
        have hne_uv' : Cu' ≠ Cv' := fun h => hnot_uv (SimpleGraph.ConnectedComponent.exact h)
        have hf_u : f Cu' = Cu := rfl
        have hf_v : f Cv' = Cu := SimpleGraph.ConnectedComponent.sound huv.reachable.symm
        have hwalk_split : ∀ {x y : Fin n} (p : G.Walk x y),
            G'.Reachable x y ∨ (G'.Reachable x u ∧ G'.Reachable v y) ∨ (G'.Reachable x v ∧ G'.Reachable u y) := by
          intro x y p
          induction p with
          | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
          | @cons a b c hab q ihq =>
            by_cases heq : s(a, b) = s(u, v)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases ihq with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h1⟩)
                · exact absurd h1.symm hnot_uv
                · exact Or.inl h2
              · rcases ihq with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h1⟩)
                · exact Or.inl h2
                · exact absurd h1 hnot_uv
            · have hab' : G'.Reachable a b := SimpleGraph.Adj.reachable ⟨hab, by simp [heq]⟩
              rcases ihq with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl (hab'.trans h1)
              · exact Or.inr (Or.inl ⟨hab'.trans h1, h2⟩)
              · exact Or.inr (Or.inr ⟨hab'.trans h1, h2⟩)
        have hfib_other : ∀ C' : G'.ConnectedComponent, C' ≠ Cv' →
            ∀ D' : G'.ConnectedComponent, D' ≠ Cv' → f C' = f D' → C' = D' := by
          intro C' hC D' hD hfeq
          obtain ⟨x, rfl⟩ := C'.exists_rep
          obtain ⟨y, rfl⟩ := D'.exists_rep
          have hxy : G.Reachable x y := SimpleGraph.ConnectedComponent.exact hfeq
          rcases hwalk_split hxy.some with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact SimpleGraph.ConnectedComponent.sound h1
          · exact absurd (SimpleGraph.ConnectedComponent.sound h2.symm) hD
          · exact absurd (SimpleGraph.ConnectedComponent.sound h1) hC
        have hcard_fib : Fintype.card G'.ConnectedComponent =
            ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun C' => f C' = C)).card := by
          rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
            (f := f) (t := (Finset.univ : Finset G.ConnectedComponent)) (fun _ _ => Finset.mem_univ _)]
        rw [hcard_fib]
        have hterm : ∀ C : G.ConnectedComponent,
            (Finset.univ.filter (fun C' => f C' = C)).card = if C = Cu then 2 else 1 := by
          intro C
          by_cases hC : C = Cu
          · subst hC
            have hset : (Finset.univ.filter (fun C' => f C' = Cu)) = {Cu', Cv'} := by
              ext C'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hfC
                by_cases hv : C' = Cv'
                · exact Or.inr hv
                · exact Or.inl (hfib_other C' hv Cu' hne_uv' (hfC.trans hf_u.symm))
              · rintro (rfl | rfl); exact hf_u; exact hf_v
            rw [hset, Finset.card_pair hne_uv']; simp
          · obtain ⟨C0, hC0⟩ := hsurj C
            have hC0_ne : C0 ≠ Cv' := fun h => hC (by rw [← hC0, h, hf_v])
            have hset : (Finset.univ.filter (fun C' => f C' = C)) = {C0} := by
              ext C'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hfC
                have hC'_ne : C' ≠ Cv' := fun h => hC (by rw [← hfC, h, hf_v])
                exact hfib_other C' hC'_ne C0 hC0_ne (hfC.trans hC0.symm)
              · rintro rfl; exact hC0
            rw [hset, Finset.card_singleton]; simp [hC]
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
        have h1 : (Finset.univ.filter (fun C : G.ConnectedComponent => C = Cu)).card = 1 := by
          have : (Finset.univ.filter (fun C : G.ConnectedComponent => C = Cu)) = {Cu} := by
            ext C; simp
          rw [this, Finset.card_singleton]
        have h2 : (Finset.univ.filter (fun C : G.ConnectedComponent => ¬ C = Cu)).card + 1 =
            Fintype.card G.ConnectedComponent := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G.ConnectedComponent))
            (p := fun C => C = Cu)
          rw [h1, Finset.card_univ] at this; omega
        omega
      have ihG' := ih G' hG' (by convert hcard')
      rw [hcc_succ] at ihG'
      omega

lemma mst_thresh_reachable_iff {n : ℕ} {P : Fin n → Point3} {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) (hmin : treeLength T P = mstLen P) (r : ℝ) (x y : Fin n) :
    (geoGraph P r).Reachable x y ↔ (threshSubgraph T P r).Reachable x y := by
  constructor
  · intro hr
    rcases hr with ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      obtain ⟨p⟩ := hT.connected a b
      have hpath_le : ∀ {u v : Fin n} (q : T.Walk u v),
          (∀ e ∈ q.edges, Sym2.lift ⟨fun s t => dist (P s) (P t), fun s t => dist_comm _ _⟩ e ≤ r) →
          (threshSubgraph T P r).Reachable u v := by
        intro u v q hq
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x0 y0 z0 hxy q' ihq =>
          have h1 : dist (P x0) (P y0) ≤ r := by
            have := hq s(x0, y0) (by simp)
            simpa using this
          have h2 : (threshSubgraph T P r).Reachable y0 z0 :=
            ihq (fun e he => hq e (by simp [he]))
          have hadj_t : (threshSubgraph T P r).Adj x0 y0 := ⟨hxy, h1⟩
          exact (SimpleGraph.Adj.reachable hadj_t).trans h2
      let q := p.toPath
      refine hpath_le q.1 ?_
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.lift_mk]
        by_contra hgt
        push Not at hgt
        have huv : T.Adj u v := q.1.adj_of_mem_edges he
        let H := T.deleteEdges {s(u, v)}
        have hcross : (H.Reachable u a ∧ H.Reachable v b) ∨ (H.Reachable u b ∧ H.Reachable v a) := by
          have hnodup : q.1.edges.Nodup := q.2.edges_nodup
          have hsplit_path : ∀ {s t : Fin n} (w : T.Walk s t), w.edges.Nodup → s(u, v) ∈ w.edges →
              (H.Reachable u s ∧ H.Reachable v t) ∨ (H.Reachable u t ∧ H.Reachable v s) := by
            intro s t w hnd hmem
            induction w with
            | nil => simp at hmem
            | @cons x0 y0 z0 hxy w' ihw =>
              simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd hmem
              rcases hmem with heq | hmem'
              · have hnot_in : s(u, v) ∉ w'.edges := by rw [heq]; exact hnd.1
                have hw'_H : H.Reachable y0 z0 := by
                  have hwalk_H : ∀ {a b : Fin n} (ww : T.Walk a b), s(u, v) ∉ ww.edges → H.Reachable a b := by
                    intro a b ww hni
                    induction ww with
                    | nil => exact SimpleGraph.Reachable.refl _
                    | @cons p0 q0 r0 hpq w'' ih'' =>
                      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hni
                      have hne' : s(p0, q0) ≠ s(u, v) := Ne.symm hni.1
                      have hadjH : H.Adj p0 q0 := ⟨hpq, by simp [hne']⟩
                      exact (SimpleGraph.Adj.reachable hadjH).trans (ih'' hni.2)
                  exact hwalk_H w' hnot_in
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl ⟨SimpleGraph.Reachable.refl u, hw'_H⟩
                · exact Or.inr ⟨hw'_H, SimpleGraph.Reachable.refl v⟩
              · have hne' : s(x0, y0) ≠ s(u, v) := fun h => hnd.1 (h ▸ hmem')
                have hxy_H : H.Reachable x0 y0 := SimpleGraph.Adj.reachable ⟨hxy, by simp [hne']⟩
                rcases ihw hnd.2 hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨h1.trans hxy_H.symm, h2⟩
                · exact Or.inr ⟨h1, h2.trans hxy_H.symm⟩
          exact hsplit_path q.1 hnodup he
        rcases hcross with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · obtain ⟨T', hT', hlen⟩ := tree_edge_swap hT huv ha hb
          have hge := mstLen_le_treeLength P T' hT'
          linarith [hab.2]
        · obtain ⟨T', hT', hlen⟩ := tree_edge_swap hT huv hb ha
          have hge := mstLen_le_treeLength P T' hT'
          rw [dist_comm (P b) (P a)] at hlen
          linarith [hab.2]
  · intro hr
    exact hr.mono (fun u v h => by
      have h1 : T.Adj u v := h.1
      exact ⟨h1.ne, h.2⟩)

lemma compCount_eq_sub_mst_edges {n : ℕ} {P : Fin n → Point3} {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) (hmin : treeLength T P = mstLen P) (r : ℝ) :
    compCount P r + (threshSubgraph T P r).edgeFinset.card = n := by
  have hcc_eq : compCount P r = Fintype.card (threshSubgraph T P r).ConnectedComponent := by
    unfold compCount
    refine Fintype.card_congr ?_
    refine Equiv.ofBijective
      (fun C => (threshSubgraph T P r).connectedComponentMk C.exists_rep.choose) ⟨?_, ?_⟩
    · intro C1 C2 h
      have hr : (threshSubgraph T P r).Reachable C1.exists_rep.choose C2.exists_rep.choose :=
        SimpleGraph.ConnectedComponent.exact h
      have hrG := (mst_thresh_reachable_iff hT hmin r _ _).mpr hr
      rw [← C1.exists_rep.choose_spec, ← C2.exists_rep.choose_spec]
      exact SimpleGraph.ConnectedComponent.sound hrG
    · intro C'
      obtain ⟨v, rfl⟩ := C'.exists_rep
      refine ⟨(geoGraph P r).connectedComponentMk v, ?_⟩
      have hspec := ((geoGraph P r).connectedComponentMk v).exists_rep.choose_spec
      have hrG : (geoGraph P r).Reachable _ v := SimpleGraph.ConnectedComponent.exact hspec
      exact SimpleGraph.ConnectedComponent.sound ((mst_thresh_reachable_iff hT hmin r _ _).mp hrG)
  rw [hcc_eq]
  have hacyc : (threshSubgraph T P r).IsAcyclic :=
    hT.isAcyclic.anti (fun _ _ h => h.1)
  exact acyclic_card_cc_add_edges (threshSubgraph T P r) hacyc

theorem kruskal_integral_le_mstLen {n : ℕ} (hn : 1 ≤ n) (P : Fin n → Point3) {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in (0 : ℝ)..R, ((compCount P r : ℝ) - 1)) ≤ mstLen P := by
  obtain ⟨T, hT, hmin⟩ := exists_mst hn P
  have hT_card : T.edgeFinset.card + 1 = n := by
    have h := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
    rw [natCard_edgeSet_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at h; exact h
  let len : Sym2 (Fin n) → ℝ := Sym2.lift ⟨fun u v => dist (P u) (P v), fun u v => dist_comm _ _⟩
  have hfn_eq : ∀ r : ℝ, ((compCount P r : ℝ) - 1) =
      ∑ e ∈ T.edgeFinset, if r < len e then (1 : ℝ) else 0 := by
    intro r
    have hcc := compCount_eq_sub_mst_edges hT hmin r
    have hpart : (threshSubgraph T P r).edgeFinset = T.edgeFinset.filter (fun e => len e ≤ r) := by
      ext e; induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, len, Sym2.lift_mk]
        rfl
    have hsum_card : (T.edgeFinset.filter (fun e => len e ≤ r)).card +
        (T.edgeFinset.filter (fun e => r < len e)).card = T.edgeFinset.card := by
      have h := Finset.card_filter_add_card_filter_not (s := T.edgeFinset) (p := fun e => len e ≤ r)
      simpa [not_le] using h
    have hnat : compCount P r = (T.edgeFinset.filter (fun e => r < len e)).card + 1 := by
      rw [hpart] at hcc; omega
    rw [hnat, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [Finset.sum_boole]
  simp_rw [hfn_eq]
  have hint : ∀ e ∈ T.edgeFinset, IntervalIntegrable (fun r : ℝ => if r < len e then (1 : ℝ) else 0) volume 0 R := by
    intro e _
    have hmeas : Measurable (fun r : ℝ => if r < len e then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
    have hintOn : IntegrableOn (fun r : ℝ => if r < len e then (1 : ℝ) else 0) (Set.Ioc 0 R) volume :=
      Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
        hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun r => by split_ifs <;> norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr hintOn
  have hsum_int : ∀ (S : Finset (Sym2 (Fin n))),
      (∀ e ∈ S, IntervalIntegrable (fun r : ℝ => if r < len e then (1 : ℝ) else 0) volume 0 R) →
      (∫ r in (0 : ℝ)..R, ∑ e ∈ S, if r < len e then (1 : ℝ) else 0) =
        ∑ e ∈ S, ∫ r in (0 : ℝ)..R, if r < len e then (1 : ℝ) else 0 := by
    intro S
    induction S using Finset.induction with
    | empty => intro _; simp
    | @insert a s has ih =>
      intro hs
      simp_rw [Finset.sum_insert has]
      have ha := hs a (Finset.mem_insert_self a s)
      have hs' : ∀ e ∈ s, IntervalIntegrable (fun r : ℝ => if r < len e then (1 : ℝ) else 0) volume 0 R :=
        fun e he => hs e (Finset.mem_insert_of_mem he)
      have hrest : IntervalIntegrable (fun r : ℝ => ∑ e ∈ s, if r < len e then (1 : ℝ) else 0) volume 0 R := by
        have hfun : (fun r : ℝ => ∑ e ∈ s, if r < len e then (1 : ℝ) else 0) =
            ∑ e ∈ s, fun r : ℝ => if r < len e then (1 : ℝ) else 0 := by ext r; simp
        rw [hfun]; exact IntervalIntegrable.sum s hs'
      rw [intervalIntegral.integral_add ha hrest, ih hs']
  rw [hsum_int T.edgeFinset hint]
  rw [← hmin, treeLength_eq_sum_edgeFinset]
  refine Finset.sum_le_sum fun e _ => ?_
  have hlen_nn : 0 ≤ len e := by
    induction e using Sym2.ind with | _ u v => simp [len]
  have hstep : (∫ r in (0 : ℝ)..R, if r < len e then (1 : ℝ) else 0) = min R (len e) := by
    rw [intervalIntegral.integral_of_le hR]
    have heq_ind : (fun r : ℝ => if r < len e then (1 : ℝ) else 0) = Set.indicator (Set.Iio (len e)) (fun _ => (1 : ℝ)) := by
      ext r; simp [Set.indicator]
    rw [heq_ind, MeasureTheory.integral_indicator measurableSet_Iio, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply measurableSet_Iio]
    have hvol : volume (Set.Iio (len e) ∩ Set.Ioc 0 R) = ENNReal.ofReal (min R (len e)) := by
      by_cases hRl : R < len e
      · have hs : Set.Iio (len e) ∩ Set.Ioc 0 R = Set.Ioc 0 R :=
          Set.inter_eq_right.mpr fun r hr => lt_of_le_of_lt hr.2 hRl
        rw [hs, Real.volume_Ioc, sub_zero, min_eq_left hRl.le]
      · have hs : Set.Iio (len e) ∩ Set.Ioc 0 R = Set.Ioo 0 (len e) := by
          ext r; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
          constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
          · rintro ⟨h2, h1⟩; exact ⟨h1, h2, le_trans h1.le (not_lt.mp hRl)⟩
        rw [hs, Real.volume_Ioo, sub_zero, min_eq_right (not_lt.mp hRl)]
    rw [hvol, ENNReal.toReal_ofReal (le_min hR hlen_nn)]
  rw [hstep]
  exact min_le_right R (len e)

theorem compCount_ge_edge_exclusion {n : ℕ} (hn : 1 ≤ n) (P : Fin n → Point3) (r : ℝ) :
    (n : ℝ) - ((1 : ℝ) / 2) * (∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j ∧ dist (P i) (P j) ≤ r ∧ emptyLune P i j ∧ no4Bypass P i j
      then (1 : ℝ) else 0) ≤ (compCount P r : ℝ) := by
  obtain ⟨T, hT, hmin⟩ := exists_mst hn P
  have hcc := compCount_eq_sub_mst_edges hT hmin r
  have hedge_le : 2 * ((threshSubgraph T P r).edgeFinset.card : ℝ) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ dist (P i) (P j) ≤ r ∧ emptyLune P i j ∧ no4Bypass P i j
        then (1 : ℝ) else 0 := by
    have h2 : 2 * ((threshSubgraph T P r).edgeFinset.card : ℝ) =
        ∑ i : Fin n, ∑ j : Fin n, if (threshSubgraph T P r).Adj i j then (1 : ℝ) else 0 := by
      have hcard := SimpleGraph.sum_degrees_eq_twice_card_edges (threshSubgraph T P r)
      have hdeg : ∀ i : Fin n, ((threshSubgraph T P r).degree i : ℝ) =
          ∑ j : Fin n, if (threshSubgraph T P r).Adj i j then (1 : ℝ) else 0 := by
        intro i
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum]
        simp only [Nat.cast_one]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp [SimpleGraph.mem_neighborFinset]
      have hsum : (∑ i : Fin n, ((threshSubgraph T P r).degree i : ℝ)) =
          2 * ((threshSubgraph T P r).edgeFinset.card : ℝ) := by
        exact_mod_cast hcard
      rw [← hsum]
      exact Finset.sum_congr rfl fun i _ => hdeg i
    rw [h2]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hadj : (threshSubgraph T P r).Adj i j
    · have hcond : i ≠ j ∧ dist (P i) (P j) ≤ r ∧ emptyLune P i j ∧ no4Bypass P i j :=
        ⟨hadj.1.ne, hadj.2, mst_edge_emptyLune hT hmin hadj.1, mst_edge_no4Bypass hT hmin hadj.1⟩
      simp [hadj, hcond]
    · simp only [hadj, ↓reduceIte]
      split_ifs <;> norm_num
  have hccR : (compCount P r : ℝ) + ((threshSubgraph T P r).edgeFinset.card : ℝ) = (n : ℝ) := by
    exact_mod_cast hcc
  linarith

end Poisson109b
