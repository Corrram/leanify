import GapLogicalSerializations.Article

namespace GapLogicalSerializations.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l⟩
  exact ⟨Term.listDecode_encode_list l, Term.encoding.encode_injective⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,l⟩
  exact ⟨BoundedFormula.listDecode_encode_list l, BoundedFormula.encoding.encode_injective⟩⟩

end GapLogicalSerializations.Proofs
