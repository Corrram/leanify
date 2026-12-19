import GapFirstOrderImages.Article

namespace GapFirstOrderImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨⟨L, M, N, s, t, f⟩, S⟩
  exact congrArg (fun T : L.Substructure N => (⟨⟨L, M, N, s, t, f⟩, T⟩ : FirstOrderTarget)) (FirstOrder.Language.Substructure.map_comap_map (S := S) (f := f))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨⟨L, M, N, s, t, f⟩, S⟩
  exact congrArg (fun T : L.Substructure M => (⟨⟨L, M, N, s, t, f⟩, T⟩ : FirstOrderSource)) (FirstOrder.Language.Substructure.comap_map_comap (S := S) (f := f))⟩

end GapFirstOrderImages.Proofs
