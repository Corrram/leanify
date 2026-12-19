import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Automorphisms on characteristic subgroups.
Regenerate the pin with

    lake exe leanify prepare tests/GapCharacteristicAutomorphismValues/article.tex --lean tests/GapCharacteristicAutomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCharacteristicAutomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCharacteristicAutomorphismValues "article.tex" "fnv1a64:25b341161a1836d6" with GapCharacteristicAutomorphismValues.vocabulary
