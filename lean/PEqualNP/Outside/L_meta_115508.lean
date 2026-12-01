import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115508

def postedNumeral0 : ℕ := ((311 * 1000000000000000000 + 926801104881923033) * 1000000000000000000 + 218505967680399528)

end PEqualNP.Outside.L_meta_115508

theorem PEqualNP.Outside.L_meta_115508 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 11 ∧
  ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = (PEqualNP.Outside.L_meta_115508.postedNumeral0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨(⟨[⟨.or, [1, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [12, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
