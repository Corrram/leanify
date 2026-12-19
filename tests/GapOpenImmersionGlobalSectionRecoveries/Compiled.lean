import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse image section isomorphism of an open immersion.
Regenerate the pin with

    lake exe leanify prepare tests/GapOpenImmersionGlobalSectionRecoveries/article.tex --lean tests/GapOpenImmersionGlobalSectionRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOpenImmersionGlobalSectionRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOpenImmersionGlobalSectionRecoveries "article.tex" "fnv1a64:b6fe2858667176c6" with GapOpenImmersionGlobalSectionRecoveries.vocabulary
