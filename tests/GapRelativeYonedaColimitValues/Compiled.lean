import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The relative Yoneda colimit comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelativeYonedaColimitValues/article.tex --lean tests/GapRelativeYonedaColimitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelativeYonedaColimitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelativeYonedaColimitValues "article.tex" "fnv1a64:ea43b80a605d94b6" with GapRelativeYonedaColimitValues.vocabulary
