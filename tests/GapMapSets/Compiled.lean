import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equicontinuous and point-separating sets of maps; block systems; systems of cliques; elliptic sequences indexed by the integers.
Regenerate the pin with

    lake exe leanify prepare tests/GapMapSets/article.tex --lean tests/GapMapSets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMapSets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMapSets "article.tex" "fnv1a64:ca5852fb63f54917" with GapMapSets.vocabulary
