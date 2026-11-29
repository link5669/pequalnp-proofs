import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74748 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983751 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [1, 14]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [19, 17]⟩, ⟨.or, [20, 18]⟩, ⟨.not, [21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
