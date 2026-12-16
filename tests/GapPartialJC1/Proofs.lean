import GapPartialJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapPartialJC1.Proofs
open GapPartialJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y f A; rfl⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro X Y z s hs t ht a ha; exact (hs a).1 (ht a ha), by
  unfold claim1; intro X Y f D hD A hA; rw [dite_eq_left (show A ⊆ PFun.Dom f from fun a ha => (hD a).1 (hA a ha))]; rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X Y f A; ext y; exact ⟨fun ⟨a, ha⟩ => ⟨a, (PFun.mem_res f A a y).1 ha⟩, fun ⟨a, ha⟩ => ⟨a, (PFun.mem_res f A a y).2 ha⟩⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ Y _ f h; exact open_dom_of_pcontinuous h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro f g h e; exact e.1.trans e.2⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro f g h; exact Partrec.turingReducible (Partrec.nat_iff.2 h)⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro f g; exact Iff.rfl⟩

end GapPartialJC1.Proofs
