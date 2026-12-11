import GapSets.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSets.Proofs
open GapSets Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ a b; exact Subsingleton.elim a b⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _; infer_instance⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _; infer_instance⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro M _ a b; exact add_comm a b⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro G _ a; exact sub_self a⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X r s; exact Relation.ReflTransGen.refl⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X r s t a h1 h2; exact h1.trans h2⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X r s; exact Relation.ReflGen.refl⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X r; exact Relation.EqvGen.is_equivalence r⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X r s t h; exact h.symm⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X r s t h; exact h.symm⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X r s t h; exact h.symm⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X r h a; obtain ⟨m, n, _, hmn⟩ := h (fun _ => a); exact hmn⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X r h s t a h1 h2; have := h; exact _root_.trans h1 h2⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X r h s t a h1 h2; have := h; exact _root_.trans h1 h2⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X r h; have := h; infer_instance⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X r a b c hac h; exact h.conn a b c hac⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X r a b h; exact h.directed a b⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro M _ A B h hA; exact hA.mono h⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro G _ A hA B hB; exact hA.subset hB⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro G _ A hA B hB; exact hA.subset hB⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro X Y _ _ _ f A h; exact h.equitableOn f⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro M _ f h; rfl⟩

end GapSets.Proofs
