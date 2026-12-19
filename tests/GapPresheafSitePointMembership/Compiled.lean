import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The family of evaluation points on a presheaf site.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafSitePointMembership/article.tex --lean tests/GapPresheafSitePointMembership/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafSitePointMembership.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafSitePointMembership "article.tex" "fnv1a64:15f4827f5b6e27da" with GapPresheafSitePointMembership.vocabulary
