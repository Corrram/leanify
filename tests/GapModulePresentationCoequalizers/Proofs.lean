import GapModulePresentationCoequalizers.Article

namespace GapModulePresentationCoequalizers.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,M,P⟩
  exact P.isColimit.fac _ WalkingParallelPair.one⟩

end GapModulePresentationCoequalizers.Proofs
