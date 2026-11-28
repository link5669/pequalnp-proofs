import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57454 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311866 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 9]⟩,
    ⟨.and, [1, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [0, 14]⟩,
    ⟨.or, [12, 15]⟩, ⟨.or, [8, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
