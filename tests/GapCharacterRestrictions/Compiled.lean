import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplicative characters on units.
Regenerate the pin with

    lake exe leanify prepare tests/GapCharacterRestrictions/article.tex --lean tests/GapCharacterRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCharacterRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCharacterRestrictions "article.tex" "fnv1a64:fd766285e1076575" with GapCharacterRestrictions.vocabulary
