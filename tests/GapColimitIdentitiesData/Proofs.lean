import GapColimitIdentitiesData.Article

namespace GapColimitIdentitiesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.cat
  let := D.dir
  congr 1
  funext i
  exact (D.data.isColimit i).desc_self⟩

end GapColimitIdentitiesData.Proofs
