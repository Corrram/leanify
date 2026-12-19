import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a section over a representable arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafOverElementRestrictions/article.tex --lean tests/GapPresheafOverElementRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafOverElementRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafOverElementRestrictions "article.tex" "fnv1a64:cf07b90314a9c924" with GapPresheafOverElementRestrictions.vocabulary
