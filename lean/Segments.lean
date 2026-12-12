import Orders

/-!
Compression through frozen letters. The small witness consists of occurrences,
not entire letters. A directed segment needs at most its two endpoint copies.
-/
namespace Ulam
open Finset Relation
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable {P : I → Ranking V} {D F : Finset (I × V)} {x y z : V}

def Active (D F : Finset (I × V)) (x : V) := ∃ i, (i,x) ∈ D ∧ (i,x) ∉ F

def Seg (P : I → Ranking V) (D F : Finset (I × V)) (x y : V) : Prop :=
  ∃ i j, (i,x) ∈ D ∧ (j,y) ∈ D ∧
    TransGen (Step P (insert (i,x) (insert (j,y) F))) x y

def Clear (P : I → Ranking V) (D F : Finset (I × V)) :=
  ∀ U ⊆ D, U.card ≤ 6 → OK P (F ∪ U)

def Dense (P : I → Ranking V) (D F : Finset (I × V)) :=
  ∀ ⦃a b⦄, Active D F a → Active D F b → a ≠ b → Step P D a b ∨ Step P D b a

omit [DecidableEq I] [DecidableEq V] in
theorem forced (hx : ¬Active D F x) {i : I} (mem : (i,x) ∈ D) : (i,x) ∈ F := by
  by_contra h
  exact hx ⟨i,mem,h⟩

theorem Step.segment (h : Step P D x y) : Seg P D F x y := by
  obtain ⟨i, h₁,h₂,lt⟩ := h
  exact ⟨i,i,h₁,h₂,.single ⟨i,mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _),lt⟩⟩

theorem Seg.tail (s : Seg P D F x y) (hy : ¬ Active D F y)
    (e : Step P D y z) : Seg P D F x z := by
  obtain ⟨i,j,hi,hj,r⟩ := s
  obtain ⟨k,hk,hz,lt⟩ := e
  have inc : insert (i,x) (insert (j,y) F) ⊆ insert (i,x) (insert (k,z) F) := by
    intro a ha
    rcases mem_insert.mp ha with eq|ha
    · exact mem_insert.mpr (Or.inl eq)
    · apply mem_insert_of_mem
      apply mem_insert_of_mem
      rcases mem_insert.mp ha with rfl|ha
      · exact forced hy hj
      · exact ha
  exact ⟨i,k,hi,hz,(TransGen.mono (fun _ _ h => Step.weaken h inc) _ _ r).tail
    ⟨k,mem_insert_of_mem (mem_insert_of_mem (forced hy hk)),
      mem_insert_of_mem (mem_insert_self _ _),lt⟩⟩

theorem Seg.support (s : Seg P D F x y) :
    ∃ U ⊆ D, U.card ≤ 2 ∧ TransGen (Step P (F ∪ U)) x y := by
  obtain ⟨i,j,hi,hj,r⟩ := s
  refine ⟨{(i,x),(j,y)},insert_subset hi (singleton_subset_iff.mpr hj), ?_,?_⟩
  · exact (card_insert_le _ _).trans (by simp)
  · have inc : insert (i,x) (insert (j,y) F) ⊆ F ∪ {(i,x),(j,y)} := by
      intro a ha
      simpa only [mem_insert, mem_union, mem_singleton, or_assoc, or_comm, or_left_comm] using ha
    exact TransGen.mono (fun _ _ h => Step.weaken h inc) _ _ r

theorem Clear.joint {a b c d e f : V} (h : Clear P D F) (r : Seg P D F a b)
    (s : Seg P D F c d) (t : Seg P D F e f) :
    ∃ q : Ranking V, q.lt a b ∧ q.lt c d ∧ q.lt e f := by
  obtain ⟨A,ha,ca,ra⟩ := r.support
  obtain ⟨B,hb,cb,rb⟩ := s.support
  obtain ⟨C,hc,cc,rc⟩ := t.support
  have bound : (A ∪ B ∪ C).card ≤ 6 := by
    have := card_union_le A B
    have := card_union_le (A ∪ B) C
    omega
  obtain ⟨q,hq⟩ := h _ (union_subset (union_subset ha hb) hc) bound
  refine ⟨q, ?_,?_,?_⟩
  · exact (hq.trim (union_subset_union (by rfl)
      (Subset.trans subset_union_left subset_union_left))).path ra
  · exact (hq.trim (union_subset_union (by rfl)
      (Subset.trans subset_union_right subset_union_left))).path rb
  · exact (hq.trim (union_subset_union (by rfl) subset_union_right)).path rc

theorem Clear.asymm (h : Clear P D F) (r : Seg P D F x y) : ¬Seg P D F y x := by
  intro s
  obtain ⟨q,h₁,h₂,_⟩ := h.joint r s r
  exact q.irrefl x (q.trans h₁ h₂)

theorem Clear.splice (h : Clear P D F) (d : Dense P D F)
    (hx : Active D F x) (hz : Active D F z) (r : Seg P D F x y)
    (s : Seg P D F y z) : Seg P D F x z := by
  have ne : x ≠ z := by rintro rfl; exact h.asymm r s
  rcases d hx hz ne with e|e
  · exact e.segment
  · obtain ⟨q,h₁,h₂,h₃⟩ := h.joint r s e.segment
    exact (q.irrefl x (q.trans (q.trans h₁ h₂) h₃)).elim

theorem Clear.compress (h : Clear P D F) (d : Dense P D F) (hx : Active D F x)
    (p : TransGen (Step P D) x y) :
    ∃ a, Active D F a ∧ (a = x ∨ Seg P D F x a) ∧ Seg P D F a y := by
  induction p with
  | single e => exact ⟨x,hx,Or.inl rfl,e.segment⟩
  | @tail b c _ e ih =>
    obtain ⟨a,ha,t,s⟩ := ih
    by_cases hb : Active D F b
    · refine ⟨b,hb,Or.inr ?_,e.segment⟩
      rcases t with rfl|t
      · exact s
      · exact h.splice d hx hb t s
    · exact ⟨a,ha,t,s.tail hb e⟩

theorem Clear.no_active_cycle (h : Clear P D F) (d : Dense P D F)
    (hx : Active D F x) (p : TransGen (Step P D) x x) : False := by
  obtain ⟨a,_,t,s⟩ := h.compress d hx p
  rcases t with rfl|t
  · exact h.asymm s s
  · exact h.asymm t s

theorem Clear.closed_step (h : Clear P D F) (d : Dense P D F)
    (e : Step P D x y) (ret : TransGen (Step P D) y x) : Step P F x y := by
  obtain ⟨i,hi,hj,lt⟩ := e
  have e : Step P D x y := ⟨i,hi,hj,lt⟩
  exact ⟨i,forced (fun a => h.no_active_cycle d a (.head e ret)) hi,
    forced (fun a => h.no_active_cycle d a (ret.tail e)) hj,lt⟩

theorem Clear.closed (h : Clear P D F) (d : Dense P D F)
    (p : TransGen (Step P D) x y) (ret : TransGen (Step P D) y x) :
    TransGen (Step P F) x y := by
  induction p with
  | single e => exact .single (h.closed_step d e ret)
  | tail r e ih => exact (ih (.head e ret)).tail (h.closed_step d e (ret.trans r))

theorem Clear.ok (h : Clear P D F) (d : Dense P D F) : OK P D := by
  have hf : OK P F := by simpa using h ∅ (empty_subset D) (by simp)
  exact ok_iff_acyclic.mpr (fun _ r => ok_iff_acyclic.mp hf _ (h.closed d r r))

theorem blocker (neg : ¬OK P D) (d : Dense P D F) :
    ∃ U ⊆ D \ F, U.card ≤ 6 ∧ ¬ OK P (F ∪ U) := by
  have hn : ¬ Clear P D F := fun h => neg (h.ok d)
  unfold Clear at hn
  push Not at hn
  obtain ⟨C,hc,cc,hneg⟩ := hn
  refine ⟨C \ F, sdiff_subset_sdiff hc (by rfl),
    (card_le_card sdiff_subset).trans cc,?_⟩
  intro ok
  apply hneg
  apply ok.trim
  intro u hu
  rcases mem_union.mp hu with hf|hc'
  · exact mem_union.mpr (.inl hf)
  by_cases hf : u ∈ F
  · exact mem_union.mpr (.inl hf)
  · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hc',hf⟩))

end Ulam
