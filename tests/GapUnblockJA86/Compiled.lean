import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 5): Representations by continuous linear maps and inner derivations.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA86/article.tex --lean tests/GapUnblockJA86/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA86.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA86 "article.tex" "fnv1a64:f546b20fc4955898" with GapUnblockJA86.vocabulary
