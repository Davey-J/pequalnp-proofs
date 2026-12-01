import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115519

def postedNumeral0 : ℕ := ((340 * 1000000000000000000 + 282366920938458759) * 1000000000000000000 + 381685141887778816)

end PEqualNP.Outside.L_meta_115519

theorem PEqualNP.Outside.L_meta_115519 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.L_meta_115519.postedNumeral0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨(⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [11, 14]⟩], 15⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
