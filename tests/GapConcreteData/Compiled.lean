import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Morphisms in concrete categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapConcreteData/article.tex --lean tests/GapConcreteData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConcreteData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConcreteData "article.tex" "fnv1a64:3fcbf41390fae070" with GapConcreteData.vocabulary
