import GapSpaces3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpaces3.Proofs
open GapSpaces3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _; exact dense_iff_closure_eq.mpr closure_closedPoints⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ h
  simp only [Nat.floor_zero] at h
  exact hasSmallInductiveDimensionLT_zero_iff.mp h⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ _ A hA; exact hA⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ _ h; exact nonLindelof_univ X (@isLindelof_univ X _ h)⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ _; exact ⟨fun h => nonLindelof_univ X h.isLindelof⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ h
  have := h.out
  let f : C((∅ : Set Unit), X) := ⟨fun x => x.2.elim, ⟨fun _ _ => by convert isOpen_empty; ext x; exact x.2.elim⟩⟩
  obtain ⟨g, -⟩ := ContinuousMap.exists_restrict_eq (X := Unit) (Y := X) isClosed_empty f
  exact ⟨g ()⟩⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ _ _; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X _ _ _; infer_instance⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X _ _ _; infer_instance⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X _ _ _; infer_instance⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ _ _; infer_instance⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ _; exact ⟨StronglyLocallyContractibleSpace.locallyContractible⟩⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X _ h; have := h.out; infer_instance⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ h; have := h.out; infer_instance⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ _ h A hA; have := h.out; exact Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hA⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ x; rfl⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro R _ _ _ M _ _ _ _; exact IsModuleTopology.toContinuousAdd R M⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X _ h _ _; exact CompactT2.Projective.extremallyDisconnected h.out⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X _ _ x; rfl⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro X _ _ _ A hA; exact hA⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro X _ _ _ A hA; exact hA⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro V _ _ _ P _ _ h
  have := h.out
  exact ⟨(Homeomorph.vaddConst (Classical.arbitrary P)).symm⟩⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro G _ _ _ P _ _ h; have := h.out; exact IsTopologicalTorsor.regularSpace (V := G)⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro G _ _ _ X _ _ _ x; rfl⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro G _ X _ _ _ x; rfl⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro G _ X _ _ _ x; rfl⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro G _ X _ _ _ x; rfl⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro G _ X _ _ _ x; rfl⟩
theorem proof28 : obligation28 := ⟨True.intro, by
  unfold claim28; intro X _ _ _ A hA; exact hA⟩
theorem proof29 : obligation29 := ⟨True.intro, by
  unfold claim29; intro X _ _ x; rfl⟩
theorem proof30 : obligation30 := ⟨True.intro, by
  unfold claim30; intro R _ M _ _ _ _ x; rfl⟩

end GapSpaces3.Proofs
