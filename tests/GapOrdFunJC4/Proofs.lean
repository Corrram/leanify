import GapOrdFunJC4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapOrdFunJC4.Proofs
open GapOrdFunJC4 Leanify.Types

-- f4fin
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; exact ⟨{ preimage := fun f => FinPartOrd.ofHom f.hom, map_preimage := fun _ => by ext; rfl, preimage_map := fun _ => by ext; rfl }⟩⟩

-- f4finbool
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; exact ⟨CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _⟩⟩

-- f4findist
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; exact ⟨{ preimage := fun f => FinBddDistLat.ofHom f.hom, map_preimage := fun _ => by ext; rfl, preimage_map := fun _ => by ext; rfl }⟩⟩

-- f4frm
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; infer_instance⟩

-- f4compl
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; infer_instance⟩

-- f4sup
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; infer_instance⟩

-- f4inf
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; infer_instance⟩

-- f4emb
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; infer_instance⟩

-- f4set
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro F G H rfl rfl rfl; with_unfolding_all rfl⟩

-- f4omega
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; infer_instance⟩

end GapOrdFunJC4.Proofs
