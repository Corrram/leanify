import GapSubquotientFractionMaps.Article

namespace GapSubquotientFractionMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ M _ _ x
  let S := x.1
  let U := x.2.1
  exact congrArg (fun z => (⟨S,U,z⟩ : SubmoduleCanonicalFraction R M)) (IsLocalizedModule.linearEquiv_apply S (Submodule.toLocalized S U) (LocalizedModule.mkLinearMap S U) x.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ M _ _ x
  let S := x.1
  let U := x.2.1
  exact congrArg (fun z => (⟨S,U,z⟩ : QuotientCanonicalFraction R M)) (IsLocalizedModule.linearEquiv_apply S (Submodule.toLocalizedQuotient S U) (LocalizedModule.mkLinearMap S (M ⧸ U)) x.2.2)⟩

end GapSubquotientFractionMaps.Proofs
