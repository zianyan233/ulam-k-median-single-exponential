import Split

/-!
The absent-type guess. Every yes instance has one with at most d types,
independently of the number of medians. A capacity check enforces distinctness.
-/
namespace Ulam
open Finset
variable {I V : Type} [Fintype I] [Fintype V]
variable {P : I → Ranking V} {A C S : Group V} {d k : ℕ}

theorem absent_bound (hs : Served P (types P) S d) :
    (types P \ S).card ≤ d := by
  obtain ⟨f,hf,he⟩ := hs
  let B := types P \ S
  let W := indices P B
  have cover : B ⊆ W.image P := by
    intro t ht
    obtain ⟨i,_,eq⟩ := mem_image.mp (mem_sdiff.mp ht).1
    exact mem_image.mpr ⟨i,mem_indices.mpr (eq.symm ▸ ht),eq⟩
  calc
    B.card ≤ W.card := (card_le_card cover).trans card_image_le
    _ = ∑ _i ∈ W, 1 := card_eq_sum_ones W
    _ ≤ bill P B f := by
      apply sum_le_sum
      intro i hi
      have notmem := (mem_sdiff.mp (mem_indices.mp hi)).2
      have pos : dist (P i) (f (P i)) ≠ 0 := by
        intro eq
        exact notmem (((zero_iff _ _).mp eq).symm ▸ hf _ (mem_types i))
      exact Nat.pos_of_ne_zero pos
    _ ≤ bill P (types P) f := bill_le sdiff_subset
    _ ≤ d := he

theorem type_bound (hs : Served P (types P) S d) :
    (types P).card ≤ S.card + d := by
  have := absent_bound hs
  have := card_sdiff_add_card (types P) S
  have h : (types P).card ≤ (types P ∪ S).card := card_le_card subset_union_left
  omega

def Capacity (V : Type) (k : ℕ) := ∃ B : Group V, k ≤ B.card

def Guess (P : I → Ranking V) (A : Group V) (k d : ℕ) : Prop :=
  A ⊆ types P ∧ A.card ≤ d ∧ (types P \ A).card ≤ k ∧
    Ledger P A (types P \ A) (k - (types P \ A).card) d

theorem from_centers (hs : S.card = k) (h : Served P (types P) S d) :
    Guess P (types P \ S) k d := by
  let A := types P \ S
  let C := types P \ A
  have inc : C ⊆ S := by
    intro t ht
    obtain ⟨ht,nt⟩ := mem_sdiff.mp ht
    by_contra no
    exact nt (mem_sdiff.mpr ⟨ht,no⟩)
  refine ⟨sdiff_subset,absent_bound h,(card_le_card inc).trans_eq hs,S \ C,
    ?_,?_⟩
  · exact (card_sdiff_of_subset inc).trans (congrArg (fun v => v-C.card) hs) |>.le
  obtain ⟨f,hf,hcost⟩ := h
  refine ⟨f,fun x hx => ?_,(bill_le sdiff_subset).trans hcost⟩
  by_cases mem : f x ∈ C
  · exact mem_union.mpr (.inl mem)
  exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hf _ (mem_sdiff.mp hx).1,mem⟩))

theorem to_centers (hc : Capacity V k) (g : Guess P A k d) : Median P k d := by
  obtain ⟨U,cu⟩ := hc
  obtain ⟨sub,_,ck,E,ce,f,hf,hb⟩ := g
  let C := types P \ A
  have c : (C ∪ E).card ≤ k := by
    have := card_union_le C E
    unfold C at *
    omega
  obtain ⟨S,inc,_,cs⟩ := exists_subsuperset_card_eq
    (s:=C ∪ E) (t:=C ∪ E ∪ U) subset_union_left c
    (cu.trans (card_le_card subset_union_right))
  let y := fun t => if t ∈ A then f t else t
  refine median_iff_served.mpr ⟨S,cs,y,?_,?_⟩
  · intro t ht
    apply inc
    by_cases ha : t ∈ A
    · rw [show y t = f t from if_pos ha]
      exact hf t ha
    · rw [show y t = t from if_neg ha]
      exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨ht,ha⟩))
  · have e : bill P C y = 0 := by
      apply sum_eq_zero
      intro i hi
      exact (zero_iff _ _).mpr (if_neg (mem_sdiff.mp (mem_indices.mp hi)).2).symm
    rw [← bill_split sub,e,zero_add,bill_local (g:=f) (fun _ ha => if_pos ha)]
    exact hb

theorem solve (P : I → Ranking V) (k d : ℕ) :
    Median P k d ↔ Capacity V k ∧ (types P).card ≤ k+d ∧ ∃ A, Guess P A k d := by
  constructor
  · intro h
    obtain ⟨S,cs,hs⟩ := median_iff_served.mp h
    exact ⟨⟨S,cs.ge⟩,cs ▸ type_bound hs,_,from_centers cs hs⟩
  · rintro ⟨cap,_,A,g⟩
    exact to_centers cap g

end Ulam
