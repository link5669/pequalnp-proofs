import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_149

def ds (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem ds_rec (n : ℕ) : ds n = n % 2 + ds (n / 2) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [ds]
  · unfold ds
    rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

theorem ds_add (a b : ℕ) : ds (a + b) ≤ ds a + ds b := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    subst h
    rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb
      simp
    · rw [ds_rec (a + b), ds_rec a, ds_rec b]
      have ha2 : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hb2 : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
      by_cases hc : a % 2 + b % 2 < 2
      · have e1 : (a + b) % 2 = a % 2 + b % 2 := by omega
        have e2 : (a + b) / 2 = a / 2 + b / 2 := by omega
        rw [e1, e2]
        have := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
        omega
      · have e1 : (a + b) % 2 = 0 := by omega
        have e2 : (a + b) / 2 = a / 2 + (b / 2 + 1) := by omega
        rw [e1, e2]
        have i1 := ih (a / 2 + (b / 2 + 1)) (by omega) (a / 2) (b / 2 + 1) rfl
        have i2 := ih (b / 2 + 1) (by omega) (b / 2) 1 rfl
        have d1 : ds 1 = 1 := by simp [ds]
        omega

theorem ds_mul_pow (m j : ℕ) : ds (m * 2 ^ j) = ds m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ds_rec, pow_succ]
    have e1 : m * (2 ^ j * 2) % 2 = 0 := by
      rw [← mul_assoc]
      exact Nat.mul_mod_left _ _
    have e2 : m * (2 ^ j * 2) / 2 = m * 2 ^ j := by
      rw [← mul_assoc]
      exact Nat.mul_div_cancel _ (by norm_num)
    rw [e1, e2, ih, zero_add]

theorem ds_le (m : ℕ) : ds m ≤ m := Nat.digit_sum_le 2 m

theorem part_one (n : ℕ) (α : Fin n → ℕ) :
    ds (∑ j, α j * 2 ^ (j : ℕ)) ≤ ∑ j, α j := by
  have h := Finset.le_sum_of_subadditive ds (by simp [ds]) ds_add Finset.univ
    (fun j : Fin n => α j * 2 ^ (j : ℕ))
  refine h.trans (Finset.sum_le_sum fun j _ => ?_)
  rw [ds_mul_pow]
  exact ds_le _

theorem part_two (n : ℕ) (α : Fin n → ℕ) :
    2 * ∑ j, α j * 2 ^ (j : ℕ) ≤ (∑ j, α j) * 2 ^ n := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ n := j.isLt
  have hp : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hj
  calc 2 * (α j * 2 ^ (j : ℕ)) = α j * 2 ^ ((j : ℕ) + 1) := by ring
    _ ≤ α j * 2 ^ n := Nat.mul_le_mul_left _ hp

end PEqualNP.Outside.L_gct_149

theorem PEqualNP.Outside.L_gct_149 : ∀ (n : ℕ) (α : Fin n → ℕ), (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j ∧ 2 * ∑ j, α j * 2 ^ (j : ℕ) ≤ (∑ j, α j) * 2 ^ n := by
  intro n α
  exact ⟨PEqualNP.Outside.L_gct_149.part_one n α, PEqualNP.Outside.L_gct_149.part_two n α⟩
