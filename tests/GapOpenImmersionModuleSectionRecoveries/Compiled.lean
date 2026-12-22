import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The module section isomorphism of an open immersion.
Regenerate the pin with

    lake exe leanify prepare tests/GapOpenImmersionModuleSectionRecoveries/article.tex --lean tests/GapOpenImmersionModuleSectionRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOpenImmersionModuleSectionRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOpenImmersionModuleSectionRecoveries "article.tex" "fnv1a64:88ee9c73e4248ebd" with GapOpenImmersionModuleSectionRecoveries.vocabulary
