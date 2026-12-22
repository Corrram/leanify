import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal constructions in types.
Regenerate the pin with

    lake exe leanify prepare tests/GapTypeParallelDiagrams/article.tex --lean tests/GapTypeParallelDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTypeParallelDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTypeParallelDiagrams "article.tex" "fnv1a64:ce294b74edae3ccf" with GapTypeParallelDiagrams.vocabulary
