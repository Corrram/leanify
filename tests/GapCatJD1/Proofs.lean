import GapCatJD1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD1.Proofs
open GapCatJD1 Leanify.Types CategoryTheory

/- karfull -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _
  exact (inferInstanceAs ((Idempotents.toKaroubi C).Full))⟩
/- karfaithful -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _
  exact (inferInstanceAs ((Idempotents.toKaroubi C).Faithful))⟩
/- karequiv -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ h
  exact (Idempotents.toKaroubi_isEquivalence C : (Idempotents.toKaroubi C).IsEquivalence)⟩
/- karidem -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ P h
  have e : P.p = 𝟙 P.X := by
    have h' : Mono P.p := h
    rw [← cancel_mono P.p, P.idem, Category.id_comp]
  refine (⟨Idempotents.Karoubi.decompId_i P, ?_, (Idempotents.Karoubi.decompId P).symm⟩ : IsIso (Idempotents.Karoubi.decompId_p P))
  ext
  simp [e]⟩
/- karunder -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ P ⟨h⟩
  refine ⟨Limits.IsInitial.ofUniqueHom (fun Q => ⟨P.p ≫ Limits.IsInitial.to h Q.X ≫ Q.p, ?_⟩) (fun Q m => ?_)⟩
  · simp [P.idem_assoc]
  · ext; exact Limits.IsInitial.hom_ext h _ _⟩
/- kari -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _ P
  exact (SplitMono.mk (Idempotents.Karoubi.decompId_p P) (Idempotents.Karoubi.decompId P).symm).mono⟩
/- karr -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C _ P
  exact (SplitEpi.mk (Idempotents.Karoubi.decompId_i P) (Idempotents.Karoubi.decompId P).symm).epi⟩
/- kariso -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro C _ P h
  have e : P.p = 𝟙 P.X := by
    have h' : Epi P.p := h
    rw [← cancel_epi P.p, P.idem, Category.comp_id]
  refine (⟨Idempotents.Karoubi.decompId_p P, (Idempotents.Karoubi.decompId P).symm, ?_⟩ : IsIso (Idempotents.Karoubi.decompId_i P))
  ext
  simp [e]⟩
/- karmap -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro C _ D _ F h
  refine ⟨fun {X Y} f g e => ?_⟩
  ext
  exact h.map_injective (congrArg Idempotents.Karoubi.Hom.f e)⟩

end GapCatJD1.Proofs
