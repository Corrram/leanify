import GapScalarRingMaps.Article

namespace GapScalarRingMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ Y _ f
  exact (RingHom.equivNatAlgHom X Y).symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ Y _ f
  exact (RingEquiv.equivNatAlgEquiv X Y).symm_apply_apply f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ Y _ f
  exact (RingHom.equivIntAlgHom X Y).symm_apply_apply f⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ Y _ f
  exact (RingEquiv.equivIntAlgEquiv X Y).symm_apply_apply f⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X _ _ Y _ _ f
  exact (RingHom.equivRatAlgHom X Y).symm_apply_apply f⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X _ _ Y _ _ f
  exact (RingEquiv.equivRatAlgEquiv X Y).symm_apply_apply f⟩

end GapScalarRingMaps.Proofs
