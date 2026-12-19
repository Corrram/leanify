import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Normal subgroups and their congruences.
Regenerate the pin with

    lake exe leanify prepare tests/GapNormalCosetClasses/article.tex --lean tests/GapNormalCosetClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNormalCosetClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNormalCosetClasses "article.tex" "fnv1a64:8ab638a6aa14e5c9" with GapNormalCosetClasses.vocabulary
