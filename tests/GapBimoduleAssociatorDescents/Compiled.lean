import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Balanced tensor products of bimodules.
Regenerate the pin with

    lake exe leanify prepare tests/GapBimoduleAssociatorDescents/article.tex --lean tests/GapBimoduleAssociatorDescents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBimoduleAssociatorDescents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBimoduleAssociatorDescents "article.tex" "fnv1a64:058d3782b531f06e" with GapBimoduleAssociatorDescents.vocabulary
