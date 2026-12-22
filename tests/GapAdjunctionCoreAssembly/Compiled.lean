import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An adjunction specified by its unit and counit.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjunctionCoreAssembly/article.tex --lean tests/GapAdjunctionCoreAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjunctionCoreAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjunctionCoreAssembly "article.tex" "fnv1a64:204a475a0437782f" with GapAdjunctionCoreAssembly.vocabulary
