import GapLimitStagesData.Article

namespace GapLimitStagesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro p h
  let := p.2.1
  let := p.2.2.1
  let := p.2.2.2.property
  exact SuccOrder.prelimitRecOn_of_isSuccPrelimit _ _ h.isSuccPrelimit⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro p h
  let := p.2.1
  let := p.2.2.1
  let := p.2.2.2.property
  exact SuccOrder.limitRecOn_of_isSuccLimit _ _ _ h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro p h
  let := p.2.1
  let := p.2.2.1
  let := p.2.2.2.property
  exact PredOrder.prelimitRecOn_of_isPredPrelimit _ _ h.isPredPrelimit⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro p h
  let := p.2.1
  let := p.2.2.1
  let := p.2.2.2.property
  exact PredOrder.colimitRecOn_of_isPredLimit _ _ _ h⟩

end GapLimitStagesData.Proofs
