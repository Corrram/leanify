import GapTranslationInverseValues.Article

namespace GapTranslationInverseValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.m
  let := D.n
  exact congrArg (Sigma.mk D) (D.e.symm.map_add_const' D.v)⟩

end GapTranslationInverseValues.Proofs
