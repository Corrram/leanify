import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Component formula for the derived counit.
Regenerate the pin with

    lake exe leanify prepare tests/GapDerivedCounitComponents/article.tex --lean tests/GapDerivedCounitComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDerivedCounitComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDerivedCounitComponents "article.tex" "fnv1a64:8da6c4c342f0e469" with GapDerivedCounitComponents.vocabulary
