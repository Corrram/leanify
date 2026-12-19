import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The order of composition in the endomorphism monoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndomorphismMonoidCompositionValues/article.tex --lean tests/GapEndomorphismMonoidCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndomorphismMonoidCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndomorphismMonoidCompositionValues "article.tex" "fnv1a64:0518ea3f29ee1b78" with GapEndomorphismMonoidCompositionValues.vocabulary
