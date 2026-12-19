import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection of a Grothendieck morphism to the base.
Regenerate the pin with

    lake exe leanify prepare tests/GapPseudofunctorGrothendieckProjections/article.tex --lean tests/GapPseudofunctorGrothendieckProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPseudofunctorGrothendieckProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPseudofunctorGrothendieckProjections "article.tex" "fnv1a64:b1ab7bfaab6abdaf" with GapPseudofunctorGrothendieckProjections.vocabulary
