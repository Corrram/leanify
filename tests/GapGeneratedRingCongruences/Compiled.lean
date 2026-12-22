import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relations generating ring congruences.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeneratedRingCongruences/article.tex --lean tests/GapGeneratedRingCongruences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeneratedRingCongruences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeneratedRingCongruences "article.tex" "fnv1a64:388f163872a80454" with GapGeneratedRingCongruences.vocabulary
