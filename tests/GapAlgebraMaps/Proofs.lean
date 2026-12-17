import GapAlgebraMaps.Article

namespace GapAlgebraMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ e
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro R _ D ⟨d, x⟩ _ y _ rfl
  exact congrArg (Sigma.mk d) (map_neg (algebraMap (Polynomial.UniversalFactorizationRing d.m d.k rfl d.p) (Polynomial.UniversalCoprimeFactorizationRing d.m d.k rfl d.p)) x)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ X _ _ P e _ f _ x y rfl
  exact map_add e.2.weightMap x y⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ _ _ X _ _ P B _
  exact B.2.symm⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ X _ _ e
  let _ := e.addM
  let _ := e.addN
  let _ := e.moduleM
  let _ := e.moduleN
  exact e.ext.le⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ X _ _ B
  let _ := B.ringA
  let _ := B.algA
  exact B.map.contract⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro X _ a b x y ⟨rfl, rfl⟩
  rfl⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro X _ a b x y ⟨rfl, rfl⟩
  rfl⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro X _ _ B
  exact B.2.injective⟩

end GapAlgebraMaps.Proofs
