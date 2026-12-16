import VerbPhrases.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Library.ComplexModel

/-! # The claims of `article.tex` as the translator states them

Each is compared with the statement written by hand: the two are the same by definition
(`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements VerbPhrases "article.tex"

namespace VerbPhrases.Stated
open Leanify.Types CategoryTheory

example : claim0 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (J : GrothendieckTopology C)
    (K : Precoverage C), JFIsCoverageOf K ∧ K.HasIsos → ∀ L : Precoverage C, JFIsCoverageOf L →
    K.Generates J ∧ ¬L.Generates J → ¬K = L) := rfl
example : claim4 = (∀ (G : Type) [Group G] (a b : G), ¬Commute a b → ¬Commute b a) := rfl
example : claim6 = (∀ f g : ℂ → ℂ, JBZeroAtImInftyOf f ∧ JBZeroAtImInftyOf g → JBBoundedAtImInftyOf f) := rfl

end VerbPhrases.Stated
