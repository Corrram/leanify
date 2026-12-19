import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction along the image of an arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseSubsiteRestrictions/article.tex --lean tests/GapDenseSubsiteRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseSubsiteRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseSubsiteRestrictions "article.tex" "fnv1a64:3b2745c2883c8ba7" with GapDenseSubsiteRestrictions.vocabulary
