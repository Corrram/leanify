import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Values of the cyclotomic character.
Regenerate the pin with

    lake exe leanify prepare tests/GapCyclotomicCharacterValues/article.tex --lean tests/GapCyclotomicCharacterValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCyclotomicCharacterValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCyclotomicCharacterValues "article.tex" "fnv1a64:b0dc725f0a8df8ed" with GapCyclotomicCharacterValues.vocabulary
