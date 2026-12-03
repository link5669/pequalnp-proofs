import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132063 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16318549673239349452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        ⟨.or, [1, 5]⟩,
        ⟨.or, [0, 3]⟩,
        ⟨.and, [2, 4]⟩,
        ⟨.and, [1, 5]⟩,
        ⟨.not, [9]⟩,
        ⟨.and, [0, 10]⟩,
        ⟨.or, [4, 6]⟩,
        ⟨.and, [1, 8]⟩,
        ⟨.not, [7]⟩,
        ⟨.and, [3, 13]⟩,
        ⟨.or, [14, 15]⟩,
        ⟨.or, [11, 16]⟩,
        ⟨.and, [12, 17]⟩],
      output := 18 }
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay C (by decide +kernel)
