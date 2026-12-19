import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps on Archimedean classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulArchimedeanEndomorphisms/article.tex --lean tests/GapMulArchimedeanEndomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulArchimedeanEndomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulArchimedeanEndomorphisms "article.tex" "fnv1a64:b0c174347e976d0c" with GapMulArchimedeanEndomorphisms.vocabulary
