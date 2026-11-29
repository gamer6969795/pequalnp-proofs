import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72404
open PEqualNP.CircuitLowerBounds

/-- A cover of the table's ones by all-ones blocks, (OR of rows) AND (OR of columns), joined by ORs;
OR groups shared by several blocks are built once. -/
def C : Circuit := ⟨[⟨.or, [7, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [17, 8]⟩, ⟨.and, [0, 18]⟩, ⟨.and, [16, 6]⟩, ⟨.and, [14, 12]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [23, 21]⟩, ⟨.or, [24, 22]⟩], 25⟩

theorem mono2 : PEqualNP.MetaComplexity.FanInTwo C := by
  have ha : PEqualNP.EdgeOwnership.AndOrOnly C := by decide
  have hl : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := by decide
  intro g hg
  exact ⟨by rcases ha g hg with h1 | h1 <;> simp [h1], hl g hg⟩

end PEqualNP.Outside.L_meta_72404

open PEqualNP.Outside.L_meta_72404 in
theorem PEqualNP.Outside.L_meta_72404 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776815 (5 * i.val + j.val)) C :=
  ⟨C, mono2, by decide, by decide, by decide⟩
