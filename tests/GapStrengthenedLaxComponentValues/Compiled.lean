import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Strengthening a lax transformation.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrengthenedLaxComponentValues/article.tex --lean tests/GapStrengthenedLaxComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrengthenedLaxComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrengthenedLaxComponentValues "article.tex" "fnv1a64:711a225e29ea4803" with GapStrengthenedLaxComponentValues.vocabulary
