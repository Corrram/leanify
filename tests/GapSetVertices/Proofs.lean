import GapSetVertices.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSetVertices.Proofs
open GapSetVertices Leanify.Types CategoryTheory

theorem projectedSection {C : Type} [Leanify.Types.SmallCategory C] (x : JFSVtConePointOf C) :
    JFSVtCompatibleOf x :=
  fun _ _ f => CategoryTheory.ConcreteCategory.congr_hom (x.1.2.π.naturality f).symm x.2
theorem colimitLeg {C : Type} [Leanify.Types.SmallCategory C] {T : JFSVtCoconeOf C}
    (H : JFSVtUniversalOf C) (h : JFSVtUniversalForOf T H) (x : JFSVtPointOf C)
    (e : JFSVtPointForOf T x) : JFSVtRepresentOf x := by
  rcases H with ⟨A,H⟩
  rcases x with ⟨B,x⟩
  change A = T at h
  change B = T at e
  subst A B
  exact H.isColimit.ι_jointly_surjective x
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply projectedSection⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i H e x h
  exact colimitLeg H e x h⟩

end GapSetVertices.Proofs
