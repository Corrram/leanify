import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting Sylow subgroups.
Regenerate the pin with

    lake exe leanify prepare tests/GapSylowRestrictions/article.tex --lean tests/GapSylowRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSylowRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSylowRestrictions "article.tex" "fnv1a64:4cd1a9e98f2405b8" with GapSylowRestrictions.vocabulary
