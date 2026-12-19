import GapOrdinalWellOrderRepresentatives.Article

namespace GapOrdinalWellOrderRepresentatives.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨o,i⟩
  exact ⟨Ordinal.ToType.mk.symm_apply_apply i, Ordinal.wellFoundedRelation.wf.apply o, (hasWellFounded_toType o).wf.apply _⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro o
  exact (Ordinal.liftOnWellOrder_type (γ := o.ToType) (fun α _ _ => @Ordinal.type α (· < ·) inferInstance) (fun _ _ _ _ _ _ h => h)).trans (Ordinal.type_toType o)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro l
  exact Lists'.subset_nil⟩

end GapOrdinalWellOrderRepresentatives.Proofs
