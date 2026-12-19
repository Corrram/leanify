import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Upper sets of Archimedean classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulArchimedeanUpperSets/article.tex --lean tests/GapMulArchimedeanUpperSets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulArchimedeanUpperSets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulArchimedeanUpperSets "article.tex" "fnv1a64:f15d4c70c186fb62" with GapMulArchimedeanUpperSets.vocabulary
