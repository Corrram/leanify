import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Directed systems of Hahn embeddings.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectedHahnSystems/article.tex --lean tests/GapDirectedHahnSystems/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectedHahnSystems.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectedHahnSystems "article.tex" "fnv1a64:26e944748f4bd66e" with GapDirectedHahnSystems.vocabulary
