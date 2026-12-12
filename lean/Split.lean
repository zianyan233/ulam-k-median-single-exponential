import Cohorts

/-! The two transitions in the subset table: skip an available new
median or charge one block of entire input types to a single median. -/
namespace Ulam
open Finset
variable {I V : Type} [Fintype I] [Fintype V]
variable {P : I → Ranking V} {A B C : Group V} {d b j : ℕ}

theorem Ledger.skip (h : Ledger P A C j d) : Ledger P A C (j+1) d := by
  obtain ⟨E,ce,hs⟩ := h
  exact ⟨E,ce.trans (Nat.le_succ _),hs⟩

theorem Ledger.combine (sub : B ⊆ A) (hb : b ≤ d) (one : One P B b)
    (l : Ledger P (A \ B) C j (d-b)) : Ledger P A C (j+1) d := by
  obtain ⟨q,hq⟩ := one
  obtain ⟨E,ce,f,hf,hcost⟩ := l
  let g := fun x => if x ∈ B then q else f x
  refine ⟨insert q E,(card_insert_le q E).trans (Nat.succ_le_succ ce),g,?_,?_⟩
  · intro x hx
    by_cases hxb : x ∈ B
    · rw [show g x = q from if_pos hxb]
      exact mem_union.mpr (Or.inr (mem_insert_self _ _))
    · rw [show g x = f x from if_neg hxb]
      exact union_subset_union (by rfl) (subset_insert _ _) (hf x (mem_sdiff.mpr ⟨hx,hxb⟩))
  · have e₀ : bill P (A \ B) g = bill P (A \ B) f :=
      bill_local (fun _ h => if_neg (mem_sdiff.mp h).2)
    have e₁ : bill P B g = bill P B (fun _ => q) :=
      bill_local (fun _ h => if_pos h)
    rw [← bill_split sub,e₀,e₁]
    omega

theorem ledger_step : Ledger P A C (j+1) d ↔ Ledger P A C j d ∨
    ∃ B ⊆ A, ∃ b ≤ d, One P B b ∧ Ledger P (A \ B) C j (d-b) := by
  constructor
  · rintro ⟨E,ce,f,hf,hcost⟩
    by_cases le : E.card ≤ j
    · exact .inl ⟨E,le,f,hf,hcost⟩
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < E.card by omega)
    let B := A.filter (fun x => f x = q)
    have sub : B ⊆ A := filter_subset _ _
    have bc : bill P (A \ B) f + bill P B f ≤ d := by rwa [bill_split sub]
    refine .inr ⟨B,sub,bill P B f,by omega,⟨q,?_⟩,E.erase q,?_,f,?_,by omega⟩
    · exact le_of_eq (bill_local (fun _ h => (mem_filter.mp h).2.symm))
    · rw [card_erase_of_mem hq]
      omega
    · intro x hx
      obtain ⟨ax,nx⟩ := mem_sdiff.mp hx
      rcases mem_union.mp (hf x ax) with h|h
      · exact mem_union.mpr (.inl h)
      exact mem_union.mpr (.inr (mem_erase.mpr
        ⟨fun eq => nx (mem_filter.mpr ⟨ax,eq⟩),h⟩))
  · rintro (skip | ⟨B,sub,b,le,o,h⟩)
    · exact skip.skip
    · exact Ledger.combine sub le o h
end Ulam
