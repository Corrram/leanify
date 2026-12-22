import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tape instructions.
Regenerate the pin with

    lake exe leanify prepare tests/GapTapeInstructionEffects/article.tex --lean tests/GapTapeInstructionEffects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTapeInstructionEffects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTapeInstructionEffects "article.tex" "fnv1a64:4e286651ea549ad1" with GapTapeInstructionEffects.vocabulary
