import GapUnblockJB1298.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1298.Proofs
open GapUnblockJB1298 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.fd
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  exact z.b.abs_det_adjustToOrientation z.o z.v⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.fd
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  exact z.b.orientation_adjustToOrientation z.o⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  let _ := z.fd
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  exact z.o.someBasis_orientation z.card⟩

end GapUnblockJB1298.Proofs
