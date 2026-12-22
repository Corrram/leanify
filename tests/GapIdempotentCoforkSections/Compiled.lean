import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The section induced by an idempotent on its coequalizer.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdempotentCoforkSections/article.tex --lean tests/GapIdempotentCoforkSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdempotentCoforkSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdempotentCoforkSections "article.tex" "fnv1a64:f43e7471d6ca8a0d" with GapIdempotentCoforkSections.vocabulary
