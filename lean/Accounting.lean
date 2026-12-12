import Absent
import Mathlib.Data.Nat.Choose.Vandermonde

/-! Exact integer bounds for the number of guesses, the table transitions
per extra slot, and the depth allowance of a one-median call. -/
namespace Ulam
open Finset
variable {α : Type}

/-- Cost of iterating all R ⊆ B ⊆ A per slot. -/
theorem transitions (A : Finset α) :
    (∑ B ∈ A.powerset, B.powerset.card) = 3 ^ A.card := by
  simp only [card_powerset]
  rw [sum_powerset_apply_card (fun k => (2:ℕ)^k),
    show (3:ℕ) = 2 + 1 from rfl,add_pow]
  simp only [nsmul_eq_mul, one_pow, mul_one, Nat.mul_comm]

theorem small_guesses (T : Finset α) (d : ℕ) :
    (T.powerset.filter (fun A => A.card ≤ d)).card ≤ (T.card+d).choose d := by
  let s := T.powerset.filter (fun A => A.card ≤ d)
  have hs : (s : Set (Finset α)).MapsTo Finset.card (range (d+1)) := by
    intro A ha
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ha).2)
  rw [show (T.powerset.filter (fun A => A.card ≤ d)).card = s.card from rfl,
    card_eq_sum_card_fiberwise hs,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_le_sum (fun i _ => ?_)
  have sub : s.filter (fun A => A.card = i) ⊆ T.powersetCard i := by
    intro A ha
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    exact mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp h₁).1,h₂⟩
  have h := card_le_card sub
  rw [card_powersetCard] at h
  exact h.trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.sub_le d i)))

theorem factorial_scale (d : ℕ) :
    d ^ d ≤ d.factorial * 4 ^ d := by
  have aux := Nat.pow_sub_le_descFactorial (2*d) d
  rw [Nat.descFactorial_eq_factorial_mul_choose] at aux
  calc
    d ^ d ≤ (2*d+1-d)^d := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := aux.trans (Nat.mul_le_mul_left _
      ((Nat.choose_le_succ _ _).trans (Nat.choose_middle_le_pow d)))

theorem scaled_binomial (t d : ℕ) :
    d ^ d * (t.choose d) ≤ (4*t)^d := by
  calc
    _ ≤ (d.factorial * 4^d) * t.choose d :=
      Nat.mul_le_mul_right _ (factorial_scale d)
    _ = 4^d * t.descFactorial d := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_comm d.factorial,Nat.mul_assoc]
    _ ≤ 4^d * t^d := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow t d)
    _ = _ := (mul_pow _ _ _).symm

theorem guess_count (T : Finset α) (k d : ℕ) (bound : T.card ≤ k+d) :
    d ^ d * (T.powerset.filter (fun A => A.card ≤ d)).card ≤ (4*(k+2*d))^d := by
  have m := (small_guesses T d).trans (Nat.choose_le_choose d
    (show T.card+d ≤ k+2*d by omega))
  exact (Nat.mul_le_mul_left _ m).trans (scaled_binomial _ _)

theorem depth_scale (d : ℕ) : 6 ^ (2*d) = (36:ℕ)^d := by rw [pow_mul]; rfl

end Ulam
