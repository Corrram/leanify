import GapCatJD4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD4.Proofs
open GapCatJD4 Leanify.Types CategoryTheory

/- freemapsurj -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ D _ F h
  refine ⟨fun X => ?_⟩
  obtain ⟨c, ⟨e⟩⟩ := h.mem_essImage X.as.as
  exact ⟨FreeGroupoid.mk c, ⟨(FreeGroupoid.of D).mapIso e⟩⟩⟩
/- pathfull -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ X Y f g
  exact ⟨fun {X Y} f => ⟨(Paths.of C).map f, composePath_toPath f⟩⟩⟩
/- pathsurj -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  exact ⟨fun X => ⟨X, ⟨Iso.refl _⟩⟩⟩⟩
/- pathone -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ X Y f g h
  have h' := congrArg (fun q => composePath q) h
  change composePath f.toPath = composePath g.toPath at h'
  simpa only [composePath_toPath] using h'⟩

end GapCatJD4.Proofs
