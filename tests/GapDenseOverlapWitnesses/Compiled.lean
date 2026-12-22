import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A chosen overlap generates a member of its sieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseOverlapWitnesses/article.tex --lean tests/GapDenseOverlapWitnesses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseOverlapWitnesses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseOverlapWitnesses "article.tex" "fnv1a64:ced178a7df1c7625" with GapDenseOverlapWitnesses.vocabulary
