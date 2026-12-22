import GapSetGluing.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSetGluing.Proofs
open GapSetGluing Leanify.Types CategoryTheory

theorem pairEquality {C : Type} (p : JFSVtPullOf C) :
    JFSVtFirstOf p = JFSVtSecondOf p := p.2.2.2.2.2
theorem classRoundTrip {C : Type} (p : JFSVtPushOf C) :
    JFSVtOrdinaryClassOf (JFSVtExpandedClassOf p) = p := by
  rcases p with ⟨X,Y,f,g,p⟩
  exact congrArg (fun z => (⟨X,Y,f,g,z⟩ : JFSVtPushOf C))
    ((CategoryTheory.Limits.Types.Pushout.equivPushout' f g).symm_apply_apply p)
theorem matchingFamily {C : Type} (s : JFSVtSectionsOf C) :
    JFSVtMatchOf s := s.2.2.2.2.property
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply pairEquality⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h
  rw [h]
  apply classRoundTrip⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  apply matchingFamily⟩

end GapSetGluing.Proofs
