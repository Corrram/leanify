import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of variables and passage to the commutative quotient.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeRingRestrictions/article.tex --lean tests/GapFreeRingRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeRingRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeRingRestrictions "article.tex" "fnv1a64:53d510ce52b2d608" with GapFreeRingRestrictions.vocabulary
