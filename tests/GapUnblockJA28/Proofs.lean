import GapUnblockJA28.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA28.Proofs
open GapUnblockJA28 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X Y g x c rfl; exact FreeAbelianGroup.map_of_apply _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro _ - _ - X c d ⟨rfl, rfl⟩; classical exact_mod_cast FreeAddGroup.norm_add_le c d⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro A _ c d a b ⟨rfl, rfl⟩; exact map_add FreeAddGroup.sum c d⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro X _ _ _ a b n ⟨k, rfl⟩ C hC h0; have ha := h0.ne'
  have hC' : {b | ArchimedeanClass.mk b = ArchimedeanClass.mk a} = C := (Set.ext hC).symm
  have h : ∃ x : X, x ≠ 0 ∧ {b | ArchimedeanClass.mk b = ArchimedeanClass.mk x} = C := ⟨a, ha, hC'⟩
  have e : ArchimedeanClass.mk h.choose = ArchimedeanClass.mk a := by
    have : h.choose ∈ {b | ArchimedeanClass.mk b = ArchimedeanClass.mk h.choose} := rfl
    rw [h.choose_spec.2] at this; exact (hC _).1 this
  have e' : FiniteArchimedeanClass.mk h.choose h.choose_spec.1 = FiniteArchimedeanClass.mk a ha := Subtype.ext e
  exact ⟨h, fun _ => ⟨k, by norm_num⟩⟩, by
  unfold claim3; rintro X _ _ _ a b n ⟨k, rfl⟩ C hC h0 hb; have ha := h0.ne'
  have hC' : {b | ArchimedeanClass.mk b = ArchimedeanClass.mk a} = C := (Set.ext hC).symm
  have h : ∃ x : X, x ≠ 0 ∧ {b | ArchimedeanClass.mk b = ArchimedeanClass.mk x} = C := ⟨a, ha, hC'⟩
  have e : ArchimedeanClass.mk h.choose = ArchimedeanClass.mk a := by
    have : h.choose ∈ {b | ArchimedeanClass.mk b = ArchimedeanClass.mk h.choose} := rfl
    rw [h.choose_spec.2] at this; exact (hC _).1 this
  have e' : FiniteArchimedeanClass.mk h.choose h.choose_spec.1 = FiniteArchimedeanClass.mk a ha := Subtype.ext e
  rw [dite_eq_left h, e', SetLike.mem_coe, FiniteArchimedeanClass.mem_ballAddSubgroup_iff] at hb
  rw [Int.floor_natCast, natCast_zsmul]
  by_cases hb0 : b = 0
  · rw [hb0, smul_zero]; exact h0.le
  · have := ArchimedeanClass.mk_lt_mk.1 ((FiniteArchimedeanClass.mk_lt_mk ha hb0).1 (hb hb0)) k
    calc k • b ≤ |k • b| := le_abs_self _
      _ = k • |b| := abs_nsmul _ _
      _ ≤ |a| := this.le
      _ = a := abs_of_pos h0⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro X _ _ _ a C hC ha
  have hC' : {b | ArchimedeanClass.mk b = ArchimedeanClass.mk a} = C := (Set.ext hC).symm
  have h : ∃ x : X, x ≠ 0 ∧ {b | ArchimedeanClass.mk b = ArchimedeanClass.mk x} = C := ⟨a, ha, hC'⟩
  have e : ArchimedeanClass.mk h.choose = ArchimedeanClass.mk a := by
    have : h.choose ∈ {b | ArchimedeanClass.mk b = ArchimedeanClass.mk h.choose} := rfl
    rw [h.choose_spec.2] at this; exact (hC _).1 this
  have e' : FiniteArchimedeanClass.mk h.choose h.choose_spec.1 = FiniteArchimedeanClass.mk a ha := Subtype.ext e
  exact h, by
  unfold claim4; intro X _ _ _ a C hC ha
  have hC' : {b | ArchimedeanClass.mk b = ArchimedeanClass.mk a} = C := (Set.ext hC).symm
  have h : ∃ x : X, x ≠ 0 ∧ {b | ArchimedeanClass.mk b = ArchimedeanClass.mk x} = C := ⟨a, ha, hC'⟩
  have e : ArchimedeanClass.mk h.choose = ArchimedeanClass.mk a := by
    have : h.choose ∈ {b | ArchimedeanClass.mk b = ArchimedeanClass.mk h.choose} := rfl
    rw [h.choose_spec.2] at this; exact (hC _).1 this
  have e' : FiniteArchimedeanClass.mk h.choose h.choose_spec.1 = FiniteArchimedeanClass.mk a ha := Subtype.ext e
  rw [dite_eq_left h, e', SetLike.mem_coe, FiniteArchimedeanClass.mem_closedBallAddSubgroup_iff]; exact fun _ => le_rfl⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro X _ _ _ a b C hC ha
  have hC' : {b | MulArchimedeanClass.mk b = MulArchimedeanClass.mk a} = C := (Set.ext hC).symm
  have h : ∃ x : X, x ≠ 1 ∧ {b | MulArchimedeanClass.mk b = MulArchimedeanClass.mk x} = C := ⟨a, ha, hC'⟩
  have e : MulArchimedeanClass.mk h.choose = MulArchimedeanClass.mk a := by
    have : h.choose ∈ {b | MulArchimedeanClass.mk b = MulArchimedeanClass.mk h.choose} := rfl
    rw [h.choose_spec.2] at this; exact (hC _).1 this
  have e' : FiniteMulArchimedeanClass.mk h.choose h.choose_spec.1 = FiniteMulArchimedeanClass.mk a ha := Subtype.ext e
  exact ⟨h, fun _ => h⟩, by
  unfold claim5; intro X _ _ _ a b C hC ha hb
  have hC' : {b | MulArchimedeanClass.mk b = MulArchimedeanClass.mk a} = C := (Set.ext hC).symm
  have h : ∃ x : X, x ≠ 1 ∧ {b | MulArchimedeanClass.mk b = MulArchimedeanClass.mk x} = C := ⟨a, ha, hC'⟩
  have e : MulArchimedeanClass.mk h.choose = MulArchimedeanClass.mk a := by
    have : h.choose ∈ {b | MulArchimedeanClass.mk b = MulArchimedeanClass.mk h.choose} := rfl
    rw [h.choose_spec.2] at this; exact (hC _).1 this
  have e' : FiniteMulArchimedeanClass.mk h.choose h.choose_spec.1 = FiniteMulArchimedeanClass.mk a ha := Subtype.ext e
  rw [dite_eq_left h, SetLike.mem_coe, FiniteMulArchimedeanClass.mem_ballSubgroup_iff] at hb
  rw [dite_eq_left h, SetLike.mem_coe, FiniteMulArchimedeanClass.mem_closedBallSubgroup_iff]; exact fun h => (hb h).le⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro X _ _ _ a b C hC ha
  have hC' : {b | MulArchimedeanClass.mk b = MulArchimedeanClass.mk a} = C := (Set.ext hC).symm
  have h : ∃ x : X, x ≠ 1 ∧ {b | MulArchimedeanClass.mk b = MulArchimedeanClass.mk x} = C := ⟨a, ha, hC'⟩
  have e : MulArchimedeanClass.mk h.choose = MulArchimedeanClass.mk a := by
    have : h.choose ∈ {b | MulArchimedeanClass.mk b = MulArchimedeanClass.mk h.choose} := rfl
    rw [h.choose_spec.2] at this; exact (hC _).1 this
  have e' : FiniteMulArchimedeanClass.mk h.choose h.choose_spec.1 = FiniteMulArchimedeanClass.mk a ha := Subtype.ext e
  exact h, by
  unfold claim6; intro X _ _ _ a b C hC ha hb
  have hC' : {b | MulArchimedeanClass.mk b = MulArchimedeanClass.mk a} = C := (Set.ext hC).symm
  have h : ∃ x : X, x ≠ 1 ∧ {b | MulArchimedeanClass.mk b = MulArchimedeanClass.mk x} = C := ⟨a, ha, hC'⟩
  have e : MulArchimedeanClass.mk h.choose = MulArchimedeanClass.mk a := by
    have : h.choose ∈ {b | MulArchimedeanClass.mk b = MulArchimedeanClass.mk h.choose} := rfl
    rw [h.choose_spec.2] at this; exact (hC _).1 this
  have e' : FiniteMulArchimedeanClass.mk h.choose h.choose_spec.1 = FiniteMulArchimedeanClass.mk a ha := Subtype.ext e
  rw [dite_eq_left h, e', SetLike.mem_coe, FiniteMulArchimedeanClass.mem_ballSubgroup_iff] at hb
  rintro rfl; exact lt_irrefl _ (hb ha)⟩

end GapUnblockJA28.Proofs
