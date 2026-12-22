import ModuleAdjectives.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as the translator states them

Each is compared with the statement written by hand: the two are the same by definition
(`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements ModuleAdjectives "article.tex"

namespace ModuleAdjectives.Stated
open Leanify.Types CategoryTheory

example : claim0 = (∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
    IsNoetherianRing R → IsNoetherian R M) := rfl
example : claim1 = (∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M],
    Module.Finite R M) := rfl
example : claim2 = (∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M], Finite M → Module.Finite R M) := rfl
example : claim3 = (∀ (R : Type) [CommRing R] (A : Type) [CommRing A] [Algebra R A], Module.Finite R A → Algebra.FiniteType R A) := rfl
example : claim4 = (∀ (R : Type) [CommRing R] [IsDomain R] (A : Type) [CommRing A] [Algebra R A], Module.Free R A → Module.IsTorsionFree R A) := rfl

end ModuleAdjectives.Stated
