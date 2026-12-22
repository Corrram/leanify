import GapConcreteComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapConcreteComparisons.Proofs
open GapConcreteComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  rcases A with ⟨X,Y,f,g,⟨a⟩⟩
  rintro ⟨b⟩ h
  change b = a at h
  subst b
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X Y ⟨⟨f⟩⟩ ⟨⟨g⟩⟩ h
  have t : g = f := funext h
  subst g
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro A
  exact A.2.2.map_point⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro A
  exact ⟨A.2.2.map_fst, A.2.2.map_snd⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro A f g x
  exact congrFun (f.2 g) x⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro A
  change Nat.card (ULift.{0} (Fin A.len)) = A.len
  simp⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro A
  rfl⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro A
  exact (HasCardinalLT.Set.isColimitCocone A.1 A.2.1 A.2.2.down).desc_self⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro A
  exact A.2.2.prop⟩

end GapConcreteComparisons.Proofs
