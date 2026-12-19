import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction and extension of finitely supported sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapDependentRestrictions/article.tex --lean tests/GapDependentRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDependentRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDependentRestrictions "article.tex" "fnv1a64:38ac77893a8ba2c6" with GapDependentRestrictions.vocabulary
