import GapPresheafYonedaCover.Article

namespace GapPresheafYonedaCover.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ x
  rcases x with ⟨R,M,m⟩
  exact congrArg (fun z => (⟨R,M,M.elementsMk m.1 z⟩ : PresheafSectionElement X)) (M.fromFreeYonedaCoproduct_app_mk m)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ x
  rcases x with ⟨R,M,m⟩
  exact congrArg (fun z => (⟨R,M,m,z⟩ : YonedaSummandMap X)) (M.ι_fromFreeYonedaCoproduct m)⟩

end GapPresheafYonedaCover.Proofs
