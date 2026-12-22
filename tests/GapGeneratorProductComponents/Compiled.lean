import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection of the canonical map to a product of targets.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeneratorProductComponents/article.tex --lean tests/GapGeneratorProductComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeneratorProductComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeneratorProductComponents "article.tex" "fnv1a64:6bc3ce2fa64ae0fa" with GapGeneratorProductComponents.vocabulary
