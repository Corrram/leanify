import GapPolynomialQuotients.Article

namespace GapPolynomialQuotients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G, q⟩ h
  exact (QPF.suppPreservation_iff_uniform (F := G)).mp h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G, q⟩ h
  exact (QPF.liftpPreservation_iff_uniform (F := G)).mpr h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G, q⟩ h
  exact (QPF.suppPreservation_iff_liftpPreservation (F := G)).mpr h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨n, G, q⟩ h
  exact (MvQPF.suppPreservation_iff_isUniform (F := G)).mp h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨n, G, q⟩ h
  exact (MvQPF.liftpPreservation_iff_uniform (F := G)).mpr h⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro ⟨n, G, q⟩ h
  exact (MvQPF.suppPreservation_iff_liftpPreservation (F := G)).mpr h⟩

end GapPolynomialQuotients.Proofs
