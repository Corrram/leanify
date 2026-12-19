import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projecting a stabilizer endomorphism to its scalar.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionStabilizerProjectionValues/article.tex --lean tests/GapActionStabilizerProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionStabilizerProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionStabilizerProjectionValues "article.tex" "fnv1a64:7e4fec00c5e49900" with GapActionStabilizerProjectionValues.vocabulary
