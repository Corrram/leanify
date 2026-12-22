import GapRulesJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapRulesJC1.Proofs
open GapRulesJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro T N R u v w h; exact Relation.ReflTransGen.single h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro T N R u v w r ⟨h, h2⟩; exact ⟨r, h, h2⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro T N R u v w ⟨h, h2⟩; exact h.trans h2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro T N R u v w s ⟨h, h2⟩; exact h.trans h2⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro T N r u v p rfl; exact (ContextFreeRule.reverse_reverse r).symm⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro T N r u v p w z ⟨rfl, rfl, rfl, h⟩; exact ContextFreeRule.Rewrites.reverse h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro c; exact Nat.Partrec.Code.exists_code.2 ⟨c, rfl⟩⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro f h; obtain ⟨c, rfl⟩ := Nat.Partrec.Code.exists_code.1 h; exact ⟨c, rfl⟩⟩

theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; intros; assumption, by
  unfold claim8; rintro f c k _ m _ n _ ⟨rfl, a, b, ha, hb, h⟩; exact ⟨a, b, ha, hb, Nat.Partrec.Code.evaln_sound (Part.mem_ofOption.1 h)⟩⟩

end GapRulesJC1.Proofs
