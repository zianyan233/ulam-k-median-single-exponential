import Charge

/-! A local search proof tree. Its label is the disjunction of the results
of its children; the only terminal tests are acyclicity and budget exhaustion.
The natural-number index bounds the number of branching nodes on any path. -/
namespace Ulam
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]

def Feasible (P : I → Ranking V) (d : ℕ) (D F : Finset (I × V)) : Prop :=
  ∃ A, F ⊆ A ∧ A ⊆ D ∧ lost A ≤ d ∧ OK P A

variable {P : I → Ranking V} {d n : ℕ} {D F U : Finset (I × V)} {z : I × V}

omit [Fintype I] [Fintype V] in
theorem Feasible.erase {A : Finset (I × V)} (h : A ⊆ D) (ha : z ∉ A) : A ⊆ D.erase z :=
  fun _ hu => mem_erase.mpr ⟨by rintro rfl; exact ha hu,h hu⟩

theorem Feasible.keep_or_drop (z : I × V) :
    Feasible P d D F ↔ Feasible P d D (insert z F) ∨ Feasible P d (D.erase z) F := by
  constructor
  · rintro ⟨A,fa,ad,lb,ok⟩
    by_cases hz' : z ∈ A
    · exact .inl ⟨A,insert_subset hz' fa,ad,lb,ok⟩
    · exact .inr ⟨A,fa,Feasible.erase ad hz',lb,ok⟩
  · rintro (⟨A,fa,ad,lb,ok⟩|⟨A,fa,ad,lb,ok⟩)
    · exact ⟨A,(insert_subset_iff.mp fa).2,ad,lb,ok⟩
    · exact ⟨A,fa,Subset.trans ad (erase_subset _ _),lb,ok⟩

theorem Feasible.block (bad : ¬OK P (F ∪ U)) :
    Feasible P d D F ↔ ∃ c ∈ U, Feasible P d (D.erase c) F := by
  constructor
  · rintro ⟨A,fa,ad,lb,ok⟩
    have no : ¬ U ⊆ A := fun inc => bad (ok.trim (union_subset fa inc))
    obtain ⟨c,hc,hc'⟩ := not_subset.mp no
    exact ⟨c,hc,A,fa,Feasible.erase ad hc',lb,ok⟩
  · rintro ⟨c,_,A,fa,ad,lb,ok⟩
    exact ⟨A,fa,Subset.trans ad (erase_subset _ _),lb,ok⟩

theorem Feasible.exhausted (eq : lost D = d) (bad : ¬OK P D) : ¬ Feasible P d D F := by
  rintro ⟨A,_,ad,lb,ok⟩
  have le : D.card ≤ A.card := by
    have a := card_sdiff_add_card_eq_card (subset_univ A)
    have b := card_sdiff_add_card_eq_card (subset_univ D)
    unfold lost at eq lb
    omega
  exact bad (eq_of_subset_of_card_le ad le ▸ ok)

inductive Plan (P : I → Ranking V) (d : ℕ) : Finset (I × V) → Finset (I × V) → ℕ → Prop → Prop
 | pass {D F : Finset (I × V)} {n : ℕ} (ok : OK P D) : Plan P d D F n True
 | fail {D F : Finset (I × V)} {n : ℕ} (eq : lost D = d) (bad : ¬OK P D) : Plan P d D F n False
 | freeze {D F : Finset (I × V)} {n : ℕ} {z : I × V} {t u : Prop} (lt : lost D < d) (hz : z ∈ D \ F) (l : Light D z.2)
     (yes : Plan P d D (insert z F) n t) (no : Plan P d (D.erase z) F n u) :
     Plan P d D F (n+1) (t ∨ u)
 | hit {D F U : Finset (I × V)} {n : ℕ} {child : I × V → Prop} (lt : lost D < d) (sub : U ⊆ D \ F)
     (cap : U.card ≤ 6) (bad : ¬OK P (F ∪ U))
     (steps : ∀ c ∈ U, Plan P d (D.erase c) F n (child c)) :
     Plan P d D F (n+1) (∃ c ∈ U, child c)

theorem Plan.correct {t : Prop} (p : Plan P d D F n t) (h : Valid d D F) :
    t ↔ Feasible P d D F := by
  induction p with
  | pass ok => exact iff_of_true trivial ⟨_,h.incl,by rfl,h.bound,ok⟩
  | fail eq bad => exact iff_of_false id (Feasible.exhausted eq bad)
  | freeze lt hz l _ _ ih₁ ih₂ =>
    rw [ih₁ (h.keep hz l),ih₂ (h.drop lt hz)]
    exact (Feasible.keep_or_drop _).symm
  | hit lt sub _ bad _ ih =>
    rw [Feasible.block bad]
    exact exists_congr (fun c => and_congr_right (fun hc => ih c hc (h.drop lt (sub hc))))

theorem Plan.build (h : Valid d D F) (budget : 2*d ≤ n + lost D + F.card) :
    Plan P d D F n (Feasible P d D F) := by
  induction n generalizing D F with
  | zero =>
    have eq : lost D = d := by have := h.charge; have := h.bound; omega
    by_cases ok : OK P D
    · have yes : Feasible P d D F := ⟨D,h.incl,by rfl,h.bound,ok⟩
      rw [propext (iff_true_intro yes)]
      exact .pass ok
    · rw [propext (iff_false_intro (Feasible.exhausted (F:=F) eq ok))]
      exact .fail eq ok
  | succ n ih =>
    by_cases ok : OK P D
    · have yes : Feasible P d D F := ⟨D,h.incl,by rfl,h.bound,ok⟩
      rw [propext (iff_true_intro yes)]
      exact .pass ok
    by_cases eq : lost D = d
    · rw [propext (iff_false_intro (Feasible.exhausted (F:=F) eq ok))]
      exact .fail eq ok
    have lt : lost D < d := lt_of_le_of_ne h.bound eq
    have branch : ∀ c ∈ D \ F, Plan P d (D.erase c) F n (Feasible P d (D.erase c) F) := by
      intro c hc
      exact ih (h.drop lt hc) (by rw [lost_drop (mem_sdiff.mp hc).1]; omega)
    by_cases q : Quiet D F
    · obtain ⟨U,sub,cap,bad⟩ := blocker ok q.dense
      rw [Feasible.block bad]
      exact Plan.hit (child:=fun c => Feasible P d (D.erase c) F) lt sub cap bad
        (fun c hc => branch c (sub hc))
    · unfold Quiet at q
      push Not at q
      obtain ⟨c,hc,l⟩ := q
      rw [Feasible.keep_or_drop c]
      exact .freeze lt hc l
        (ih (h.keep hc l) (by rw [card_insert_of_notMem (mem_sdiff.mp hc).2]; omega))
        (branch c hc)

theorem single (P : I → Ranking V) (d : ℕ) :
    Plan P d univ ∅ (2*d) (∃ q, Cost P q ≤ d) := by
  have e : Feasible P d univ ∅ ↔ ∃ q, Cost P q ≤ d := by
    rw [median_iff]
    simp [Feasible]
  rw [← e]
  exact Plan.build (initial d) (by simp)

theorem single_correct {t : Prop} (p : Plan P d univ ∅ n t) :
    t ↔ ∃ q, Cost P q ≤ d :=
  (p.correct (initial d)).trans ((single P d).correct (initial d)).symm

end Ulam
