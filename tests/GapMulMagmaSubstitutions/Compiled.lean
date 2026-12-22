import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Substitution and reassociation.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulMagmaSubstitutions/article.tex --lean tests/GapMulMagmaSubstitutions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulMagmaSubstitutions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulMagmaSubstitutions "article.tex" "fnv1a64:202060dea5475047" with GapMulMagmaSubstitutions.vocabulary
