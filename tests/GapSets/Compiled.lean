import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`), segment A, round 2: sets with one element or with a code, the closures of a relation and kinds of relations, sets without progressions, dissociated sets, and maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapSets/article.tex --lean tests/GapSets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSets "article.tex" "fnv1a64:1f149fe5917f0f00" with GapSets.vocabulary
