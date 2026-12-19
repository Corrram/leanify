import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Precomposition for module presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapModulePrecomposition/article.tex --lean tests/GapModulePrecomposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModulePrecomposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModulePrecomposition "article.tex" "fnv1a64:fa17216d77fb12ea" with GapModulePrecomposition.vocabulary
