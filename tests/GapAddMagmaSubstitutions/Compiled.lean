import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Substitution and reassociation.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddMagmaSubstitutions/article.tex --lean tests/GapAddMagmaSubstitutions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddMagmaSubstitutions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddMagmaSubstitutions "article.tex" "fnv1a64:6563e6c55b54b6f9" with GapAddMagmaSubstitutions.vocabulary
