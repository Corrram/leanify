import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a presheaf from a sheaf for the bottom topology.
Regenerate the pin with

    lake exe leanify prepare tests/GapBottomTopologyPresentations/article.tex --lean tests/GapBottomTopologyPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBottomTopologyPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBottomTopologyPresentations "article.tex" "fnv1a64:210f188dde87f89c" with GapBottomTopologyPresentations.vocabulary
