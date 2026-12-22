import GapConcreteData.Article

namespace GapConcreteData.Proofs
open Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X Y f h
  let _ : IsIso f := h
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X Y f h
  let _ : IsIso f := h
  infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X Y f h
  let _ : IsIso f := h
  infer_instance⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X Y f h
  let _ : IsIso f := h
  infer_instance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X Y f h
  let _ : IsIso f := h
  infer_instance⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X Y f h
  let _ : IsIso f := h
  infer_instance⟩

end GapConcreteData.Proofs
