import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows from the initial element of a corepresentable functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapCorepresentableInitialElementArrowValues/article.tex --lean tests/GapCorepresentableInitialElementArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCorepresentableInitialElementArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCorepresentableInitialElementArrowValues "article.tex" "fnv1a64:c700f81851512588" with GapCorepresentableInitialElementArrowValues.vocabulary
