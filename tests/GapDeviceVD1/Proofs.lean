import GapDeviceVD1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVD1.Proofs
open GapDeviceVD1 Leanify.Types CategoryTheory

/- terminalmorphism -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact h.some.hom_ext _ _⟩
/- initialmorphism -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; exact h.some.hom_ext _ _⟩
/- productlegs -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; exact Limits.BinaryFan.IsLimit.hom_ext h.1.some h.2.1 h.2.2⟩
/- coproductlegs -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; exact Limits.BinaryCofan.IsColimit.hom_ext h.1.some h.2.1 h.2.2⟩
/- congruencepost -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; exact h.2.toIsStableUnderPostcomp⟩
/- congruencepre -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; exact h.2.toIsStableUnderPrecomp⟩
/- congruencerefl -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i f g u v r h; exact h.2.equivalence.refl f⟩
/- lefthomotopic -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; exact HomotopicalAlgebra.LeftHomotopyRel.symm h⟩
/- righthomotopic -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; exact HomotopicalAlgebra.RightHomotopyRel.symm h⟩
/- homrelshift -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩
/- productfamily -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i X I Y f h; have : IsIso ((Limits.limit.isLimit (Discrete.functor Y)).lift (Limits.Fan.mk X f)) := h; exact ⟨Limits.IsLimit.ofPointIso (Limits.limit.isLimit _)⟩⟩

end GapDeviceVD1.Proofs
