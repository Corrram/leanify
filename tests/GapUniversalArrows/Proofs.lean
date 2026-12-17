import GapUniversalArrows.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUniversalArrows.Proofs
open GapUniversalArrows Leanify.Types CategoryTheory

theorem structuredRigid {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    (P : JFPrStructuredOf C D) (h : JFPrStructuredUniversalOf P) : JFPrStructuredRigidOf P := by
  obtain ⟨e⟩ := h
  exact ⟨fun f g => Limits.IsInitial.hom_ext e f g⟩

theorem costructuredRigid {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    (P : JFPrCostructuredOf C D) (h : JFPrCostructuredUniversalOf P) : JFPrCostructuredRigidOf P := by
  obtain ⟨e⟩ := h
  exact ⟨fun f g => Limits.IsTerminal.hom_ext e f g⟩

theorem denseIso {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    {F G : UFunctorOf C D} {Y : D} (h : JFPrDenseAtOf Y F) (e : UNatIsoRelOf F G) :
    JFPrDenseAtOf Y G := by
  obtain ⟨p⟩ := h
  obtain ⟨i⟩ := e
  exact ⟨p.ofNatIso i⟩
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h
  exact structuredRigid _ h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h
  exact costructuredRigid _ h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i h
  exact denseIso h.1 h.2⟩

end GapUniversalArrows.Proofs
