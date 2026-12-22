import GapPresentationSectionEvaluation.Article

namespace GapPresentationSectionEvaluation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,I,P,x⟩
  exact P.aeval_val_σ x⟩

end GapPresentationSectionEvaluation.Proofs
