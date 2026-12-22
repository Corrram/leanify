import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit of the functor category equivalence for actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionEquivalenceUnitValues/article.tex --lean tests/GapActionEquivalenceUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionEquivalenceUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionEquivalenceUnitValues "article.tex" "fnv1a64:ff009cd111683e61" with GapActionEquivalenceUnitValues.vocabulary
