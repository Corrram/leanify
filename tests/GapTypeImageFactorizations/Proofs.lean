import GapTypeImageFactorizations.Article

namespace GapTypeImageFactorizations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,a⟩
  exact (Types.isImage f).lift_fac a⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f⟩
  apply (cancel_mono (Types.monoFactorisation f).m).mp
  rw [IsImage.lift_fac, Category.id_comp]⟩

end GapTypeImageFactorizations.Proofs
