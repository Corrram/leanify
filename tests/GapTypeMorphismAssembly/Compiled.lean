import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A function between sets and an argument.
Regenerate the pin with

    lake exe leanify prepare tests/GapTypeMorphismAssembly/article.tex --lean tests/GapTypeMorphismAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTypeMorphismAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTypeMorphismAssembly "article.tex" "fnv1a64:7319cd16b71e72de" with GapTypeMorphismAssembly.vocabulary
