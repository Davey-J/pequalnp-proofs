import PEqualNP.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_115678

def appendGate (g : Gate) (xs : List Bool) : List Bool :=
  xs ++ [g.op.eval (g.inputs.map fun i => xs.getD i false)]

def runGates (gs : List Gate) (xs : List Bool) : List Bool :=
  gs.foldl (fun w g => appendGate g w) xs

theorem previousWire (xs : List Bool) (b : Bool) (i : ℕ) (hi : i ≠ xs.length) :
    (xs ++ [b]).getD i false = xs.getD i false := by
  by_cases small : i < xs.length
  · exact List.getD_append _ _ _ _ small
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem countedTraceInputs (gs : List Gate) (fan : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (n : ℕ) (outputs : Finset ℕ) :
    ∃ reads : Finset ℕ,
      reads.card ≤ gs.countP (fun g => g.inputs.length == 2) + outputs.card ∧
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
        have ht : T.card ≤ S.card - 1 + g.inputs.length := by
          dsimp [T]
          simp only [ite_eq_left h]
          calc
            ((S.erase n) ∪ g.inputs.toFinset).card ≤ (S.erase n).card + g.inputs.toFinset.card := hu
            _ = S.card - 1 + g.inputs.toFinset.card := by rw [Finset.card_erase_of_mem h]
            _ ≤ S.card - 1 + g.inputs.length := Nat.add_le_add_left hcard _
        by_cases two : g.inputs.length = 2
        · have count : (g :: gs).countP (fun a => a.inputs.length == 2) =
              gs.countP (fun a => a.inputs.length == 2) + 1 := by simp [two]
          rw [count]
          omega
        · have small : g.inputs.length ≤ 1 := by omega
          have count : (g :: gs).countP (fun a => a.inputs.length == 2) =
              gs.countP (fun a => a.inputs.length == 2) := by simp [two]
          rw [count]
          omega
      · have eqT : T = S := by simp [T, h]
        rw [eqT]
        simp only [List.countP_cons]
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

theorem oneEachRowsAgree {n m : ℕ} (u u' : Fin n) (v : Fin m) (k : ℕ)
    (hne : k ≠ u.val) (hne' : k ≠ u'.val) :
    (PEqualNP.Represents.oneEach u v).getD k false =
      (PEqualNP.Represents.oneEach u' v).getD k false := by
  unfold PEqualNP.Represents.oneEach
  by_cases small : k < n
  · rw [List.getD_append _ _ _ _ (by simpa only [List.length_ofFn] using small),
        List.getD_append _ _ _ _ (by simpa only [List.length_ofFn] using small)]
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using small),
        List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using small)]
    simp only [List.getElem_ofFn]
    have ne : (⟨k, small⟩ : Fin n) ≠ u := fun eq => hne (congrArg Fin.val eq)
    have ne' : (⟨k, small⟩ : Fin n) ≠ u' := fun eq => hne' (congrArg Fin.val eq)
    simp [ne, ne']
  · rw [List.getD_append_right _ _ _ _ (by simp; omega),
        List.getD_append_right _ _ _ _ (by simp; omega)]
    simp

theorem oneEachColsAgree {n m : ℕ} (u : Fin n) (v v' : Fin m) (k : ℕ)
    (hne : k ≠ n + v.val) (hne' : k ≠ n + v'.val) :
    (PEqualNP.Represents.oneEach u v).getD k false =
      (PEqualNP.Represents.oneEach u v').getD k false := by
  unfold PEqualNP.Represents.oneEach
  by_cases small : k < n
  · rw [List.getD_append _ _ _ _ (by simpa only [List.length_ofFn] using small),
        List.getD_append _ _ _ _ (by simpa only [List.length_ofFn] using small)]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega),
        List.getD_append_right _ _ _ _ (by simp; omega)]
    by_cases col : k - n < m
    · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using col),
          List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using col)]
      simp only [List.getElem_ofFn]
      have ne : (⟨k - n, col⟩ : Fin m) ≠ v := by
        intro eq
        have hv : k - n = v.val := congrArg Fin.val eq
        apply hne
        exact (Nat.add_sub_of_le (Nat.le_of_not_gt small)).symm.trans (congrArg (Nat.add n) hv)
      have ne' : (⟨k - n, col⟩ : Fin m) ≠ v' := by
        intro eq
        have hv : k - n = v'.val := congrArg Fin.val eq
        apply hne'
        exact (Nat.add_sub_of_le (Nat.le_of_not_gt small)).symm.trans (congrArg (Nat.add n) hv)
      simp [ne, ne']
    · rw [List.getD_eq_default _ _ (by simp; omega),
          List.getD_eq_default _ _ (by simp; omega)]

theorem outsideSupport (n m : ℕ) (C : Circuit) (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∃ T : Finset ℕ,
      T.card ≤ C.gates.countP (fun g => g.inputs.length == 2) + 1 ∧
      (∀ u u' : Fin n, u.val ∉ T → u'.val ∉ T → ∀ v : Fin m,
        C.eval (PEqualNP.Represents.oneEach u v) = C.eval (PEqualNP.Represents.oneEach u' v)) ∧
      (∀ v v' : Fin m, n + v.val ∉ T → n + v'.val ∉ T → ∀ u : Fin n,
        C.eval (PEqualNP.Represents.oneEach u v) = C.eval (PEqualNP.Represents.oneEach u v')) := by
  obtain ⟨T, bound, agree⟩ := countedTraceInputs C.gates fan (n + m) {C.output}
  refine ⟨T, by simpa using bound, ?_, ?_⟩
  · intro u u' hu hu' v
    have same := agree (PEqualNP.Represents.oneEach u v) (PEqualNP.Represents.oneEach u' v)
      (by simp [PEqualNP.Represents.oneEach]) (by simp [PEqualNP.Represents.oneEach]) (by
        intro k hk
        exact oneEachRowsAgree u u' v k (fun eq => hu (eq ▸ hk)) (fun eq => hu' (eq ▸ hk))) C.output (by simp)
    exact same
  · intro v v' hv hv' u
    have same := agree (PEqualNP.Represents.oneEach u v) (PEqualNP.Represents.oneEach u v')
      (by simp [PEqualNP.Represents.oneEach]) (by simp [PEqualNP.Represents.oneEach]) (by
        intro k hk
        exact oneEachColsAgree u v v' k (fun eq => hv (eq ▸ hk)) (fun eq => hv' (eq ▸ hk))) C.output (by simp)
    exact same

theorem pairwise_error_count {α : Type*} [DecidableEq α]
    (A : Finset α) (err : α → ℕ) (d : ℕ)
    (hpair : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → d ≤ err x + err y) :
    d * A.card ≤ d + 2 * A.sum err := by
  classical
  by_cases hA : A.Nonempty
  · obtain ⟨p, hp, hmin⟩ := A.exists_min_image err hA
    have hpoint : ∀ x ∈ A.erase p, d ≤ 2 * err x := by
      intro x hx
      obtain ⟨hxp, hxA⟩ := Finset.mem_erase.mp hx
      have hdist := hpair x hxA p hp hxp
      have hleast := hmin x hxA
      omega
    have hsum : d * (A.erase p).card ≤ 2 * (A.erase p).sum err := by
      calc
        d * (A.erase p).card = (A.erase p).sum (fun _ => d) := by
          simp [Nat.mul_comm]
        _ ≤ (A.erase p).sum (fun x => 2 * err x) :=
          Finset.sum_le_sum hpoint
        _ = 2 * (A.erase p).sum err := by rw [Finset.mul_sum]
    have htotal : (A.erase p).sum err ≤ A.sum err := by
      have hadd : (A.erase p).sum err + err p = A.sum err :=
        A.sum_erase_add err hp
      omega
    have hcard := Finset.card_erase_add_one hp
    calc
      d * A.card = d * ((A.erase p).card + 1) := by rw [hcard]
      _ = d * (A.erase p).card + d := Nat.mul_succ _ _
      _ ≤ 2 * (A.erase p).sum err + d := Nat.add_le_add_right hsum d
      _ ≤ d + 2 * A.sum err := by omega
  · have hzero : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    simp

open scoped BigOperators

def rowErrors {α : Type*} {β : Type*} (S : Finset β)
    (F P : α → β → Bool) (r : α) : ℕ :=
  (S.filter fun s => P r s ≠ F r s).card

theorem row_disagreement_le_errors {α : Type*} {β : Type*}
    (S : Finset β) (F P : α → β → Bool) (x y : α)
    (same : ∀ s ∈ S, P x s = P y s) :
    (S.filter fun s => F x s ≠ F y s).card ≤
      rowErrors S F P x + rowErrors S F P y := by
  classical
  calc
    (S.filter fun s => F x s ≠ F y s).card ≤
        ((S.filter fun s => P x s ≠ F x s) ∪
          (S.filter fun s => P y s ≠ F y s)).card := by
      apply Finset.card_le_card
      intro s hs
      obtain ⟨hS, diff⟩ := Finset.mem_filter.mp hs
      apply Finset.mem_union.mpr
      by_cases hx : P x s = F x s
      · right
        apply Finset.mem_filter.mpr
        refine ⟨hS, ?_⟩
        intro hy
        exact diff (hx.symm.trans ((same s hS).trans hy))
      · exact Or.inl (Finset.mem_filter.mpr ⟨hS, hx⟩)
    _ ≤ rowErrors S F P x + rowErrors S F P y :=
      Finset.card_union_le _ _

theorem sum_rowErrors_eq_errors {α : Type*} {β : Type*}
    (R : Finset α) (S : Finset β) (F P : α → β → Bool) :
    (∑ r ∈ R, rowErrors S F P r) =
      ((R ×ˢ S).filter fun z => P z.1 z.2 ≠ F z.1 z.2).card := by
  classical
  simp only [rowErrors, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

theorem sum_colErrors_eq_errors {α : Type*} {β : Type*}
    (R : Finset α) (S : Finset β) (F P : α → β → Bool) :
    (∑ s ∈ S, rowErrors R (Function.swap F) (Function.swap P) s) =
      ((R ×ˢ S).filter fun z => P z.1 z.2 ≠ F z.1 z.2).card := by
  classical
  simp only [rowErrors, Function.swap, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_comm

theorem usedInputsBound {n m : ℕ} (R : Finset (Fin n)) (S : Finset (Fin m)) (T : Finset ℕ) :
    (R.filter fun r => r.val ∈ T).card + (S.filter fun s => n + s.val ∈ T).card ≤ T.card := by
  let A := R.filter fun r => r.val ∈ T
  let B := S.filter fun s => n + s.val ∈ T
  let rows := A.image Fin.val
  let cols := B.image (fun s => n + s.val)
  have hRows : rows.card = A.card := Finset.card_image_of_injective A Fin.val_injective
  have hCols : cols.card = B.card := Finset.card_image_of_injective B (by
    intro x y h
    apply Fin.ext
    exact Nat.add_left_cancel h)
  have apart : Disjoint rows cols := by
    refine Finset.disjoint_left.mpr ?_
    intro i hr hc
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨s, _, h⟩ := Finset.mem_image.mp hc
    have small := r.isLt
    omega
  have within : rows ∪ cols ⊆ T := by
    intro i hi
    rcases Finset.mem_union.mp hi with hr | hc
    · obtain ⟨r, h, rfl⟩ := Finset.mem_image.mp hr
      exact (Finset.mem_filter.mp h).2
    · obtain ⟨s, h, rfl⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp h).2
  have h := Finset.card_le_card within
  rw [Finset.card_union_of_disjoint apart, hRows, hCols] at h
  exact h

theorem combineBounds (r s ur us mr ms b d e : ℕ)
    (hr : ur + mr = r) (hs : us + ms = s) (hused : ur + us ≤ b + 1)
    (hrow : d * mr ≤ d + 2 * e) (hcol : d * ms ≤ d + 2 * e) :
    d * (r + s) ≤ d * (b + 3) + 4 * e := by
  have h := Nat.mul_le_mul_left d hused
  have hr' := congrArg (d * ·) hr
  have hs' := congrArg (d * ·) hs
  simp only [Nat.mul_add, Nat.mul_one] at h hr' hs' ⊢
  omega

theorem inactiveAxisBound {α β : Type*} [DecidableEq α] (A : Finset α) (B : Finset β)
    (wire : α → ℕ) (T : Finset ℕ) (F P : α → β → Bool) (d e : ℕ)
    (dist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → d ≤ (B.filter fun z => F x z ≠ F y z).card)
    (agree : ∀ x y, wire x ∉ T → wire y ∉ T → ∀ z, P x z = P y z)
    (total : A.sum (rowErrors B F P) = e) :
    d * (A.filter fun x => wire x ∉ T).card ≤ d + 2 * e := by
  let missing := A.filter fun x => wire x ∉ T
  have hpair : ∀ x ∈ missing, ∀ y ∈ missing, x ≠ y → d ≤ rowErrors B F P x + rowErrors B F P y := by
    intro x hx y hy ne
    obtain ⟨inX, absentX⟩ := Finset.mem_filter.mp hx
    obtain ⟨inY, absentY⟩ := Finset.mem_filter.mp hy
    exact (dist x inX y inY ne).trans
      (row_disagreement_le_errors B F P x y (fun z _ => agree x y absentX absentY z))
  have hbudget := pairwise_error_count missing (rowErrors B F P) d hpair
  have small : missing.sum (rowErrors B F P) ≤ A.sum (rowErrors B F P) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  rw [total] at small
  change d * missing.card ≤ d + 2 * e
  omega

end PEqualNP.Outside.L_meta_115678

open PEqualNP.Outside.L_meta_115678

theorem PEqualNP.Outside.L_meta_115678 : (∀ (n m : ℕ) (F : Fin n → Fin m → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (R : Finset (Fin n)) (S : Finset (Fin m)) (d : ℕ),
  (∀ g ∈ C.gates, g.inputs.length ≤ 2) →
  (∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → d ≤ (S.filter (fun s => F r s ≠ F r' s)).card) →
  (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → d ≤ (R.filter (fun r => F r s ≠ F r s')).card) →
  d * (R.card + S.card) ≤
    d * (C.gates.countP (fun gate => gate.inputs.length == 2) + 6) +
    4 * ((R ×ˢ S).filter (fun z => C.eval (PEqualNP.Represents.oneEach z.1 z.2) ≠ F z.1 z.2)).card) := by
  intro n m F C R S d fan farRows farCols
  let P := fun (r : Fin n) (s : Fin m) => C.eval (PEqualNP.Represents.oneEach r s)
  let errors := ((R ×ˢ S).filter fun z => P z.1 z.2 ≠ F z.1 z.2).card
  obtain ⟨T, cost, rowsAgree, colsAgree⟩ := outsideSupport n m C fan
  have rowBound := inactiveAxisBound R S Fin.val T F P d errors farRows rowsAgree
    (sum_rowErrors_eq_errors R S F P)
  have colBound := inactiveAxisBound S R (fun s => n + s.val) T (Function.swap F)
    (Function.swap P) d errors farCols colsAgree (sum_colErrors_eq_errors R S F P)
  have sharp := combineBounds _ _ _ _ _ _ _ _ _
    (Finset.card_filter_add_card_filter_not (s := R) (fun r => r.val ∈ T))
    (Finset.card_filter_add_card_filter_not (s := S) (fun s => n + s.val ∈ T))
    ((usedInputsBound R S T).trans cost) rowBound colBound
  exact sharp.trans (Nat.add_le_add_right (Nat.mul_le_mul_left d (by omega)) _)
