import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivariant inclusion on embedded tuples.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkedSubactionEmbeddings/article.tex --lean tests/GapMarkedSubactionEmbeddings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkedSubactionEmbeddings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkedSubactionEmbeddings "article.tex" "fnv1a64:dbdfbb8d4df61b2d" with GapMarkedSubactionEmbeddings.vocabulary
