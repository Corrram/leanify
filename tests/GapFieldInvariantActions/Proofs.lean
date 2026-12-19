import GapFieldInvariantActions.Article

namespace GapFieldInvariantActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ K _ d h
  let _ := d.1
  change IsInvariantSubfield M d.2 at h
  apply Set.ext
  intro x
  change (∀ m : M, m • x ∈ d.2) ↔ x ∈ d.2
  exact ⟨fun hx => one_smul M x ▸ hx 1, fun hx m => h.smul_mem m hx⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ L _ _ H h
  change H = ⊤ at h
  subst H
  exact top_fixedByFinite⟩

end GapFieldInvariantActions.Proofs
