import GapFlatCotangentHomology.Article

namespace GapFlatCotangentHomology.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ P x _
  let _ := x.2.1.property
  exact congrArg (fun y => (⟨x.1,x.2.1,y⟩ : FlatHomologyTensor R A)) ((x.1.tensorH1CotangentOfFlat x.2.1.val).symm_apply_apply x.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ P x _
  exact congrArg (fun y => (⟨x.1,y⟩ : CotangentOfExtensionKernel R A)) (x.1.cotangentEquivCotangentKer.apply_symm_apply x.2)⟩

end GapFlatCotangentHomology.Proofs
