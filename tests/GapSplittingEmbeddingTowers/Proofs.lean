import GapSplittingEmbeddingTowers.Article

namespace GapSplittingEmbeddingTowers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ L _ _ b x _
  let d := x.1
  let _ := d.2.1
  let _ := d.2.2.1
  let _ := d.2.2.2.2.1
  let _ := d.2.2.2.2.2.val
  let _ : Algebra F d.2.2.2.1 := Algebra.compHom _ (algebraMap F L)
  let _ := d.2.2.2.2.2.property.1
  let _ : IsScalarTower F L d.2.2.2.1 := IsScalarTower.of_algebraMap_eq' rfl
  exact congrArg (Sigma.mk d) ((Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (F := F) (K := d.1) d.2.2.2.1 L d.2.2.2.2.2.property.2).apply_symm_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ L _ _ b x _
  let d := x.1
  let _ := d.2.1
  let _ := d.2.2.1
  let _ := d.2.2.2.2.1
  let _ := d.2.2.2.2.2.val
  let _ : Algebra F d.2.2.2.1 := Algebra.compHom _ (algebraMap F L)
  let _ := d.2.2.2.2.2.property.1
  let _ : IsScalarTower F L d.2.2.2.1 := IsScalarTower.of_algebraMap_eq' rfl
  exact congrArg (Sigma.mk d) ((Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (F := F) (K := d.1) d.2.2.2.1 L d.2.2.2.2.2.property.2).symm_apply_apply x.2)⟩

end GapSplittingEmbeddingTowers.Proofs
