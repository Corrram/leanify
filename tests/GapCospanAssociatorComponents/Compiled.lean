import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Base components of a cospan associator.
Regenerate the pin with

    lake exe leanify prepare tests/GapCospanAssociatorComponents/article.tex --lean tests/GapCospanAssociatorComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCospanAssociatorComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCospanAssociatorComponents "article.tex" "fnv1a64:f46098deb5f0644f" with GapCospanAssociatorComponents.vocabulary
