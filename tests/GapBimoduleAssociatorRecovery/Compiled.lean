import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery by the inverse bimodule associator.
Regenerate the pin with

    lake exe leanify prepare tests/GapBimoduleAssociatorRecovery/article.tex --lean tests/GapBimoduleAssociatorRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBimoduleAssociatorRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBimoduleAssociatorRecovery "article.tex" "fnv1a64:c67abdf4e7eed78c" with GapBimoduleAssociatorRecovery.vocabulary
