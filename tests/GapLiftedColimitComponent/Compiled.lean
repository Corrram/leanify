import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal component of a lifted colimit.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedColimitComponent/article.tex --lean tests/GapLiftedColimitComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedColimitComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedColimitComponent "article.tex" "fnv1a64:c34684abc5a53106" with GapLiftedColimitComponent.vocabulary
