import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): LinearMapCompositionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearMapCompositionAssembly/article.tex --lean tests/GapLinearMapCompositionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearMapCompositionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearMapCompositionAssembly "article.tex" "fnv1a64:6390629b6c157d6f" with GapLinearMapCompositionAssembly.vocabulary
