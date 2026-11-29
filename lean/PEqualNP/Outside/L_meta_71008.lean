import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_71008 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54095285367 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [6, 19]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [13, 20]⟩, ⟨.and, [14, 17]⟩, ⟨.and, [1, 18]⟩, ⟨.and, [16, 10]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩], 29⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
