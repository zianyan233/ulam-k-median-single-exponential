import Mathlib.Order.Extension.Linear
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset

/-! Finite occurrences and a linear-extension characterization of Ulam medians. -/
namespace Ulam
open Finset Relation
variable {I V : Type}

/-- A permutation written as its strict comparison table. -/
structure Ranking (V : Type) where
  lt : V → V → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  total : ∀ {x y}, x ≠ y → lt x y ∨ lt y x

def Common (P Q : Ranking V) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, P.lt x y → Q.lt x y

theorem Common.iff_order {P Q : Ranking V} {S : Finset V} (h : Common P Q S)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) : P.lt x y ↔ Q.lt x y := by
  refine ⟨h x hx y hy, fun hxy => ?_⟩
  have hne : x ≠ y := by rintro rfl; exact Q.irrefl x hxy
  rcases P.total hne with hxy'|hyx
  · exact hxy'
  · exact (Q.irrefl x (Q.trans hxy (h y hy x hx hyx))).elim

def Step (P : I → Ranking V) (D : Finset (I × V)) (x y : V) : Prop :=
  ∃ i, (i, x) ∈ D ∧ (i, y) ∈ D ∧ (P i).lt x y

def Fits (P : I → Ranking V) (D : Finset (I × V)) (Q : Ranking V) : Prop :=
  ∀ ⦃x y⦄, Step P D x y → Q.lt x y

def OK (P : I → Ranking V) (D : Finset (I × V)) := ∃ Q, Fits P D Q

variable {P : I → Ranking V} {D E : Finset (I × V)} {Q : Ranking V} {x y : V}

theorem Step.weaken (h : Step P D x y) (inc : D ⊆ E) : Step P E x y := by
  obtain ⟨i, h₁, h₂, h₃⟩ := h
  exact ⟨i, inc h₁, inc h₂, h₃⟩

theorem Fits.path (h : Fits P D Q) (r : TransGen (Step P D) x y) : Q.lt x y := by
  induction r with
  | single e => exact h e
  | tail _ e ih => exact Q.trans ih (h e)

theorem Fits.trim (h : Fits P E Q) (inc : D ⊆ E) : Fits P D Q :=
  fun _ _ e => h (e.weaken inc)

theorem OK.trim (h : OK P E) (inc : D ⊆ E) : OK P D :=
  let ⟨q, hq⟩ := h
  ⟨q, hq.trim inc⟩

theorem ok_iff_acyclic : OK P D ↔ ∀ z, ¬ TransGen (Step P D) z z := by
  constructor
  · rintro ⟨q,hq⟩ z hz
    exact q.irrefl z (hq.path hz)
  intro ac
  let R := TransGen (Step P D)
  let T := fun x y => x = y ∨ R x y
  have : IsPartialOrder V T := by
    refine { refl := fun _ => Or.inl rfl, trans := ?_, antisymm := ?_ }
    · rintro x y z (rfl|h) (rfl|g)
      · exact Or.inl rfl
      · exact Or.inr g
      · exact Or.inr h
      · exact Or.inr (h.trans g)
    · rintro x y (h|h) (g|g)
      · exact h
      · exact h
      · exact g.symm
      · exact (ac x (h.trans g)).elim
  obtain ⟨S, hs, le⟩ := extend_partialOrder T
  let q : Ranking V := {
    lt := fun a b => S a b ∧ a ≠ b
    irrefl := fun _ h => h.2 rfl
    total := by
      intro a b h
      exact (hs.total a b).imp (fun e => ⟨e,h⟩) (fun e => ⟨e,h.symm⟩)
    trans := by
      intro a b c hab hbc
      exact ⟨hs.trans a b c hab.1 hbc.1, by
        rintro rfl
        exact hab.2 (hs.antisymm a b hab.1 hbc.1)⟩ }
  refine ⟨q, fun a b e => ⟨le a b (Or.inr (.single e)), ?_⟩⟩
  rintro rfl
  exact ac a (.single e)

section Distance
variable [Fintype V]

theorem has_common (A B : Ranking V) : ∃ l : ℕ, ∃ S : Finset V,
    Common A B S ∧ l = Fintype.card V - S.card :=
  ⟨_, ∅, by simp [Common], rfl⟩

/-- n minus the length of a longest common subsequence. -/
noncomputable def dist (A B : Ranking V) : ℕ := by
  classical
  exact Nat.find (has_common A B)

theorem dist_witness (A B : Ranking V) : ∃ S : Finset V,
    Common A B S ∧ dist A B = Fintype.card V - S.card := by
  classical
  exact Nat.find_spec (has_common A B)

theorem dist_bound (A B : Ranking V) {S : Finset V} (h : Common A B S) :
    dist A B ≤ Fintype.card V - S.card := by
  classical
  exact Nat.find_min' (has_common A B) ⟨S,h,rfl⟩

variable [DecidableEq I] [DecidableEq V] [Fintype I]

def row (D : Finset (I × V)) (i : I) := univ.filter (fun x => (i, x) ∈ D)
def col (D : Finset (I × V)) (x : V) := univ.filter (fun i => (i, x) ∈ D)
def lost (D : Finset (I × V)) := (univ \ D).card
noncomputable def Cost (P : I → Ranking V) (Q : Ranking V) := ∑ i, dist (P i) Q

theorem sum_row (A : Finset (I × V)) : ∑ i, (row A i).card = A.card := by
  have e : (univ.filter (fun z : I × V => z ∈ A)) = A := by ext z; simp
  conv_rhs => rw [← e, card_eq_sum_ones, sum_filter, ← univ_product_univ, sum_product]
  simp only [row, card_eq_sum_ones, sum_filter]

theorem sum_col (A : Finset (I × V)) : ∑ x, (col A x).card = A.card := by
  have e : (univ.filter (fun z : I × V => z ∈ A)) = A := by ext z; simp
  conv_rhs => rw [← e, card_eq_sum_ones, sum_filter, ← univ_product_univ, sum_product]
  simp only [col, card_eq_sum_ones, sum_filter]
  rw [sum_comm]

theorem lost_row (A : Finset (I × V)) :
    lost A = ∑ i, (Fintype.card V - (row A i).card) := by
  rw [lost, ← sum_row]
  refine sum_congr rfl (fun i _ => ?_)
  have h : row (univ \ A) i = univ \ row A i := by ext x; simp [row]
  rw [h, card_sdiff_of_subset (subset_univ _), card_univ]

theorem lost_col (A : Finset (I × V)) :
    lost A = ∑ x, (Fintype.card I - (col A x).card) := by
  rw [lost, ← sum_col]
  refine sum_congr rfl (fun x _ => ?_)
  have h : col (univ \ A) x = univ \ col A x := by ext i; simp [col]
  rw [h, card_sdiff_of_subset (subset_univ _), card_univ]

omit [Fintype I] in
theorem fits_iff_row : Fits P D Q ↔ ∀ i, Common (P i) Q (row D i) := by
  constructor
  · intro h i x hx y hy hxy
    exact h ⟨i, (mem_filter.mp hx).2, (mem_filter.mp hy).2, hxy⟩
  · rintro h x y ⟨i,hx,hy,hxy⟩
    exact h i x (mem_filter.mpr ⟨mem_univ _, hx⟩) y (mem_filter.mpr ⟨mem_univ _, hy⟩) hxy

theorem median_iff {d : ℕ} :
    (∃ q, Cost P q ≤ d) ↔ ∃ A, lost A ≤ d ∧ OK P A := by
  constructor
  · rintro ⟨q,hq⟩
    choose s hs eq using fun i => dist_witness (P i) q
    let A := univ.filter (fun z : I × V => z.2 ∈ s z.1)
    have h : ∀ i, row A i = s i := by intro i; ext x; simp [row,A]
    refine ⟨A, ?_, q, fits_iff_row.mpr (fun i => h i ▸ hs i)⟩
    rw [lost_row]
    simpa only [Cost, eq, h] using hq
  · rintro ⟨A,ha,q,hq⟩
    refine ⟨q, le_trans ?_ ha⟩
    rw [lost_row]
    exact sum_le_sum (fun i _ => dist_bound _ _ ((fits_iff_row.mp hq) i))

end Distance
end Ulam
