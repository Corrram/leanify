import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Acting on sections of extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulExtensionOrbits/article.tex --lean tests/GapMulExtensionOrbits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulExtensionOrbits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulExtensionOrbits "article.tex" "fnv1a64:3259a609fd7e551c" with GapMulExtensionOrbits.vocabulary
