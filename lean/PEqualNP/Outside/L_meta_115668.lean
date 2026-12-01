import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_115668

def appendGate (g : Gate) (xs : List Bool) : List Bool :=
  xs ++ [g.op.eval (g.inputs.map fun i => xs.getD i false)]

def runGates (gs : List Gate) (xs : List Bool) : List Bool :=
  gs.foldl (fun w g => appendGate g w) xs

theorem previousWire (xs : List Bool) (b : Bool) (i : ℕ) (hi : i ≠ xs.length) :
    (xs ++ [b]).getD i false = xs.getD i false := by
  by_cases small : i < xs.length
  · exact List.getD_append _ _ _ _ small
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem traceInputs (gs : List Gate) (fan : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (n : ℕ) (outputs : Finset ℕ) :
    ∃ reads : Finset ℕ, reads.card ≤ gs.length + outputs.card ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ i ∈ reads, x.getD i false = y.getD i false) →
      ∀ j ∈ outputs, (runGates gs x).getD j false = (runGates gs y).getD j false := by
  induction gs generalizing n with
  | nil => exact ⟨outputs, by simp, fun _ _ _ _ agree => agree⟩
  | cons g gs ih =>
    obtain ⟨S, bound, step⟩ := ih (fun a ha => fan a (List.mem_cons_of_mem _ ha)) (n + 1)
    let T := (S.erase n) ∪ (if n ∈ S then g.inputs.toFinset else ∅)
    refine ⟨T, ?_, ?_⟩
    · have hfan := fan g List.mem_cons_self
      have hcard := List.toFinset_card_le g.inputs
      by_cases h : n ∈ S
      · have hpos := Finset.card_pos.mpr ⟨n, h⟩
        have hu := Finset.card_union_le (S.erase n) g.inputs.toFinset
        simp only [T, ite_eq_left h, List.length_cons, Finset.card_erase_of_mem h] at *
        omega
      · simp [T, h]
        omega
    · intro x y hx hy agree
      apply step (appendGate g x) (appendGate g y) (by simp [appendGate, hx]) (by simp [appendGate, hy])
      intro i hi
      by_cases fresh : i = n
      · subst i
        have same : g.inputs.map (fun k => x.getD k false) = g.inputs.map (fun k => y.getD k false) := by
          apply List.map_congr_left
          intro k hk
          exact agree k (by simp [T, hi, hk])
        simp [appendGate, ← hx, show x.length = y.length by omega]
        exact congrArg g.op.eval same
      · have old := agree i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fresh, hi⟩))
        exact (previousWire x _ i (by omega)).trans (old.trans (previousWire y _ i (by omega)).symm)

end PEqualNP.Outside.L_meta_115668

open PEqualNP.Outside.L_meta_115668

theorem PEqualNP.Outside.L_meta_115668 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 4 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 65534 (∑ i : Fin 4, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 4 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 65534 (∑ i : Fin 4, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro gates o basis _ computes
  refine ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 5]⟩], 6, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp
  · obtain ⟨S, budget, agree⟩ := traceInputs gates (fun g hg => (basis g hg).2) 4 {o}
    have needed : Finset.range 4 ⊆ S := by
      intro i hi
      have small := Finset.mem_range.mp hi
      let k : Fin 4 := ⟨i, small⟩
      let zero : Fin 4 → Bool := fun _ => false
      let one : Fin 4 → Bool := fun j => decide (j = k)
      by_contra missing
      have same := agree (List.ofFn zero) (List.ofFn one) (by simp) (by simp) (by
        intro j hj
        have ne : j ≠ i := fun eq => missing (eq ▸ hj)
        by_cases hj4 : j < 4
        · have diff : (⟨j, hj4⟩ : Fin 4) ≠ k := fun e => ne (congrArg Fin.val e)
          rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hj4),
              List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hj4)]
          simp only [List.getElem_ofFn]
          exact (decide_eq_false diff).symm
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
        ) o (by simp)
      change (Circuit.mk gates o).eval (List.ofFn zero) = (Circuit.mk gates o).eval (List.ofFn one) at same
      rw [computes, computes] at same
      have separates : ∀ t : Fin 4,
          Nat.testBit 65534 (∑ j : Fin 4, if (false : Bool) then 2 ^ (j : ℕ) else 0) ≠
          Nat.testBit 65534 (∑ j : Fin 4, if decide (j = t) then 2 ^ (j : ℕ) else 0) := by decide +kernel
      exact separates k same
    have large := Finset.card_le_card needed
    simp only [Finset.card_range, Finset.card_singleton] at large budget
    change 3 ≤ gates.length
    omega
  · decide +kernel
