import Segments

/-!
Surviving symbols that are not yet settled have strict majority whenever
the binary freeze rule is exhausted. Every retained frozen occurrence can
then be charged against an already lost occurrence of the same symbol.
-/
namespace Ulam
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
variable {P : I → Ranking V} {D F : Finset (I × V)} {z : I × V}

def Light (D : Finset (I × V)) (x : V) :=
  2 * (col D x).card ≤ Fintype.card I

def Quiet (D F : Finset (I × V)) :=
  ∀ u ∈ D \ F, ¬ Light D u.2

theorem Quiet.dense (h : Quiet D F) : Dense P D F := by
  intro x y hx hy hne
  obtain ⟨i,hi,hi'⟩ := hx
  obtain ⟨j,hj,hj'⟩ := hy
  have nx : ¬Light D x := h (i,x) (mem_sdiff.mpr ⟨hi,hi'⟩)
  have ny : ¬Light D y := h (j,y) (mem_sdiff.mpr ⟨hj,hj'⟩)
  have hot : 0 < (col D x ∩ col D y).card := by
    unfold Light at nx ny
    have := card_union_add_card_inter (col D x) (col D y)
    have := card_le_univ (col D x ∪ col D y)
    omega
  obtain ⟨k,hk⟩ := card_pos.mp hot
  obtain ⟨hx',hy'⟩ := mem_inter.mp hk
  have h₁ := (mem_filter.mp hx').2
  have h₂ := (mem_filter.mp hy').2
  rcases (P k).total hne with lt|lt
  · exact .inl ⟨k,h₁,h₂,lt⟩
  · exact .inr ⟨k,h₂,h₁,lt⟩

variable [Fintype V] {d : ℕ}

structure Valid (d : ℕ) (D F : Finset (I × V)) : Prop where
  incl : F ⊆ D
  bound : lost D ≤ d
  light : ∀ u ∈ F, Light D u.2

theorem Valid.charge (h : Valid d D F) : F.card ≤ lost D := by
  rw [← sum_col, lost_col]
  apply sum_le_sum
  intro x _
  by_cases he : (col F x).Nonempty
  · obtain ⟨i,hi⟩ := he
    have lit : Light D x := h.light _ (mem_filter.mp hi).2
    have sub : col F x ⊆ col D x :=
      fun _ hl => mem_filter.mpr ⟨mem_univ _,h.incl (mem_filter.mp hl).2⟩
    have := card_le_card sub
    unfold Light at lit
    omega
  · simp [not_nonempty_iff_eq_empty.mp he]

theorem lost_drop (hz : z ∈ D) : lost (D.erase z) = lost D + 1 := by
  unfold lost
  have eq : univ \ D.erase z = insert z (univ \ D) := by
    ext t
    by_cases ht : t = z <;> simp [ht, hz]
  rw [eq,card_insert_of_notMem (by simp [hz])]

theorem Valid.drop (h : Valid d D F) (lt : lost D < d) (hz : z ∈ D \ F) :
    Valid d (D.erase z) F := by
  obtain ⟨mem,absent⟩ := mem_sdiff.mp hz
  refine ⟨?_,by rw [lost_drop mem]; exact lt,?_⟩
  · exact fun u hu => mem_erase.mpr ⟨by rintro rfl; exact absent hu,h.incl hu⟩
  intro u hu
  have sub : col (D.erase z) u.2 ⊆ col D u.2 :=
    fun _ hi => mem_filter.mpr ⟨mem_univ _, (mem_erase.mp (mem_filter.mp hi).2).2⟩
  have := card_le_card sub
  have h₁ := h.light u hu
  unfold Light at h₁ ⊢
  omega

theorem Valid.keep (h : Valid d D F) (hz : z ∈ D \ F) (l : Light D z.2) :
    Valid d D (insert z F) := by
  refine ⟨insert_subset (mem_sdiff.mp hz).1 h.incl,h.bound,?_⟩
  intro u hu
  rcases mem_insert.mp hu with rfl|hu
  · exact l
  · exact h.light u hu

theorem initial (d : ℕ) : Valid d (univ : Finset (I × V)) ∅ :=
  ⟨empty_subset _,by simp [lost],by simp⟩

end Ulam
