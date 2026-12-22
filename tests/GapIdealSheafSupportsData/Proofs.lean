import GapIdealSheafSupportsData.Article

namespace GapIdealSheafSupportsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X I _
  exact congrArg (fun s : Set I.1 => (⟨I.1,s⟩ : SchemeSubsetData)) I.2.supportSet_eq_iInter_zeroLocus⟩

end GapIdealSheafSupportsData.Proofs
