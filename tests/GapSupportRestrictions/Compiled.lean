import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction and evaluation of finitely supported functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapSupportRestrictions/article.tex --lean tests/GapSupportRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSupportRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSupportRestrictions "article.tex" "fnv1a64:f2d49c3e32903363" with GapSupportRestrictions.vocabulary
