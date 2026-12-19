import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Values of forms of weight zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstantModularValues/article.tex --lean tests/GapConstantModularValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstantModularValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstantModularValues "article.tex" "fnv1a64:acf9ab877a41453c" with GapConstantModularValues.vocabulary
