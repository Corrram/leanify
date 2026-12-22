import GapTopologicalBasisRealizers.Article

namespace GapTopologicalBasisRealizers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨b,e,i⟩
  exact ⟨Ctop.ofEquiv_val e b i, Ctop.ofEquiv_val e b i⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨t,x,s,ho,hx⟩
  rfl⟩

end GapTopologicalBasisRealizers.Proofs
