import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring the core inclusion through the core.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoreInclusionFactorComponentValues/article.tex --lean tests/GapCoreInclusionFactorComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoreInclusionFactorComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoreInclusionFactorComponentValues "article.tex" "fnv1a64:9229730279269b8b" with GapCoreInclusionFactorComponentValues.vocabulary
