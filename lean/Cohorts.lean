import Plans
import Mathlib.Data.Finset.Max

/-! Distinct input types only govern splitting. Their full multiplicities
are retained in the distance sum and in each one-cluster call. -/
namespace Ulam
open Finset
variable {I V : Type}

noncomputable instance rankingEq (V : Type) : DecidableEq (Ranking V) :=
  Classical.typeDecidableEq _

theorem Ranking.eq_of_lt {A B : Ranking V} (h : ∀ x y, A.lt x y ↔ B.lt x y) :
    A = B := by
  cases A
  cases B
  congr
  exact funext fun x => funext fun y => propext (h x y)

variable [Fintype V]

theorem zero_iff (A B : Ranking V) : dist A B = 0 ↔ A = B := by
  constructor
  · intro eq
    obtain ⟨s,hs,he⟩ := dist_witness A B
    have cs := card_le_univ s
    have e : s = univ := eq_univ_of_card s (by omega)
    subst s
    exact Ranking.eq_of_lt (fun x y => hs.iff_order (mem_univ x) (mem_univ y))
  · rintro rfl
    have bound := dist_bound A A (S:=univ) (fun _ _ _ _ lt => lt)
    simpa using bound

variable [Fintype I] (P : I → Ranking V)
abbrev Group (V : Type) := Finset (Ranking V)
noncomputable def types : Group V := univ.image P
noncomputable def indices (A : Group V) : Finset I := univ.filter (fun i => P i ∈ A)
noncomputable def bill (A : Group V) (f : Ranking V → Ranking V) : ℕ :=
  ∑ i ∈ indices P A, dist (P i) (f (P i))

def One (A : Group V) (b : ℕ) := ∃ q, bill P A (fun _ => q) ≤ b

def Served (A S : Group V) (d : ℕ) : Prop :=
  ∃ f, (∀ t ∈ A, f t ∈ S) ∧ bill P A f ≤ d

def Ledger (A C : Group V) (j d : ℕ) : Prop :=
  ∃ E : Group V, E.card ≤ j ∧ Served P A (C ∪ E) d

def Nearest (A S : Group V) (f : Ranking V → Ranking V) : Prop :=
  ∀ t ∈ A, f t ∈ S ∧ ∀ q ∈ S, dist t (f t) ≤ dist t q

def Median (k d : ℕ) : Prop :=
  ∃ S : Group V, ∃ f, S.card = k ∧ Nearest (types P) S f ∧ ∑ i, dist (P i) (f (P i)) ≤ d

variable {P} {A B C S : Group V} {f g : Ranking V → Ranking V} {d k : ℕ}

omit [Fintype V] in
theorem mem_types (i : I) : P i ∈ types P :=
  mem_image.mpr ⟨i,mem_univ i,rfl⟩

omit [Fintype V] in
theorem mem_indices {i : I} : i ∈ indices P A ↔ P i ∈ A := by simp [indices]

theorem bill_total : bill P (types P) f = ∑ i, dist (P i) (f (P i)) := by
  have e : indices P (types P) = univ := by ext; simp [mem_indices,mem_types]
  rw [bill, e]

theorem bill_local (hf : ∀ u ∈ A, f u = g u) : bill P A f = bill P A g := by
  exact sum_congr rfl (fun i hi => by rw [hf _ (mem_indices.mp hi)])

theorem bill_split (h : B ⊆ A) :
    bill P (A \ B) f + bill P B f = bill P A f := by
  classical
  have e : indices P (A \ B) = indices P A \ indices P B := by
    ext
    simp [mem_indices]
  unfold bill
  rw [e]
  exact sum_sdiff (fun _ hi => mem_indices.mpr (h (mem_indices.mp hi)))

theorem bill_le (h : B ⊆ A) : bill P B f ≤ bill P A f := by
  rw [← bill_split h]
  exact Nat.le_add_left _ _

theorem bill_nearest (hs : Nearest A S f) (hg : ∀ t ∈ A, g t ∈ S) :
    bill P A f ≤ bill P A g := by
  apply sum_le_sum
  intro i hi
  have h := mem_indices.mp hi
  exact (hs _ h).2 _ (hg _ h)

theorem served_iff : Served P A S d ↔ ∃ q, Nearest A S q ∧ bill P A q ≤ d := by
  constructor
  · rintro ⟨g,hg,he⟩
    by_cases h : S.Nonempty
    · choose q hq hq' using fun u => S.exists_min_image (dist u) h
      have hn : Nearest A S q := fun u _ => ⟨hq u,hq' u⟩
      exact ⟨q,hn,(bill_nearest hn hg).trans he⟩
    · exact ⟨g,fun t ht => (h ⟨g t,hg t ht⟩).elim,he⟩
  · rintro ⟨q,hq,he⟩
    exact ⟨q,fun t ht => (hq t ht).1,he⟩

theorem median_iff_served :
    Median P k d ↔ ∃ S : Group V, S.card = k ∧ Served P (types P) S d := by
  constructor
  · rintro ⟨S,f,hs,hf,he⟩
    exact ⟨S,hs,f,fun t ht => (hf t ht).1,by rwa [bill_total]⟩
  · rintro ⟨S,hs,h⟩
    obtain ⟨f,hf,he⟩ := served_iff.mp h
    exact ⟨S,f,hs,hf,by rwa [bill_total] at he⟩

theorem ledger_zero : Ledger P A C 0 d ↔ Served P A C d := by
  simp [Ledger]

theorem one_single (P : I → Ranking V) (A : Group V) (b : ℕ) :
    One P A b ↔ ∃ q, Cost (fun i : ↥(indices P A) => P i) q ≤ b := by
  unfold One bill Cost
  refine exists_congr (fun q => ?_)
  rw [sum_subtype (indices P A) (fun _ => Iff.rfl)]

theorem one_plan [DecidableEq I] [DecidableEq V] (P : I → Ranking V)
    (A : Group V) (b : ℕ) :
    Plan (fun i : ↥(indices P A) => P i) b univ ∅ (2*b) (One P A b) := by
  rw [one_single]
  exact single _ _

end Ulam
