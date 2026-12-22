import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Complementary order ideals and filters.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrimePairProjections/article.tex --lean tests/GapPrimePairProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrimePairProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrimePairProjections "article.tex" "fnv1a64:28c917220e14f75b" with GapPrimePairProjections.vocabulary
