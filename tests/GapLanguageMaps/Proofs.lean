import GapLanguageMaps.Article

/-! # Arity preservation and formulas in context -/

namespace GapLanguageMaps.Proofs
open Leanify.Types

private theorem functionArity {f g : FunctionSymbolData} {h : LanguageMapData}
    (a : FunctionSymbolDataImage g h f) : FunctionSymbolDataArity g = FunctionSymbolDataArity f := by
  obtain ⟨_, _, rfl, rfl⟩ := a
  rfl

private theorem relationArity {f g : RelationSymbolData} {h : LanguageMapData}
    (a : RelationSymbolDataImage g h f) : RelationSymbolDataArity g = RelationSymbolDataArity f := by
  obtain ⟨_, _, rfl, rfl⟩ := a
  rfl

private theorem atomicQF {X : Type} {p : FormulaContextData X} (h : FormulaContextAtomic p) :
    FormulaContextQF p := h.isQF

private theorem normalizePrenex {X : Type} (p : FormulaContextData X) :
    FormulaContextPrenex (FormulaContextNormalize p) :=
  FirstOrder.Language.BoundedFormula.toPrenex_isPrenex _

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact functionArity h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; exact relationArity h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro L M h f hf g hg a
  obtain ⟨_, _, rfl, rfl⟩ := a
  exact hf⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro L M h f hf g hg a
  obtain ⟨_, _, rfl, rfl⟩ := a
  exact hg⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; exact atomicQF h⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; exact normalizePrenex _⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; assumption⟩

end GapLanguageMaps.Proofs
