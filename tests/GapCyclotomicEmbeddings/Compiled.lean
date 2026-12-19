import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Choosing the image of a primitive root.
Regenerate the pin with

    lake exe leanify prepare tests/GapCyclotomicEmbeddings/article.tex --lean tests/GapCyclotomicEmbeddings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCyclotomicEmbeddings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCyclotomicEmbeddings "article.tex" "fnv1a64:0f92056e20848866" with GapCyclotomicEmbeddings.vocabulary
