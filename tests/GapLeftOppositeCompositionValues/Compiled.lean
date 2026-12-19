import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left opposite of a composite.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftOppositeCompositionValues/article.tex --lean tests/GapLeftOppositeCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftOppositeCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftOppositeCompositionValues "article.tex" "fnv1a64:1ce042f59eea5d04" with GapLeftOppositeCompositionValues.vocabulary
