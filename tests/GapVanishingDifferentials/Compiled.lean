import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homology with a vanishing differential.
Regenerate the pin with

    lake exe leanify prepare tests/GapVanishingDifferentials/article.tex --lean tests/GapVanishingDifferentials/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVanishingDifferentials.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVanishingDifferentials "article.tex" "fnv1a64:472e9858b479f30a" with GapVanishingDifferentials.vocabulary
