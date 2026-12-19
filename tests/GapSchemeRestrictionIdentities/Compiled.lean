import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of schemes to open subsets.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeRestrictionIdentities/article.tex --lean tests/GapSchemeRestrictionIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeRestrictionIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeRestrictionIdentities "article.tex" "fnv1a64:8dd486d10d446293" with GapSchemeRestrictionIdentities.vocabulary
