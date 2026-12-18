import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting the index of a family.
Regenerate the pin with

    lake exe leanify prepare tests/GapFibreRestrictions/article.tex --lean tests/GapFibreRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFibreRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFibreRestrictions "article.tex" "fnv1a64:becb45bd2043879a" with GapFibreRestrictions.vocabulary
