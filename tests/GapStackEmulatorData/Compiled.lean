import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Single-tape simulation of a stack machine.
Regenerate the pin with

    lake exe leanify prepare tests/GapStackEmulatorData/article.tex --lean tests/GapStackEmulatorData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStackEmulatorData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStackEmulatorData "article.tex" "fnv1a64:acbbbc7492cdfb79" with GapStackEmulatorData.vocabulary
