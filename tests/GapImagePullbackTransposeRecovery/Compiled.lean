import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a subobject map under the image and pullback adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagePullbackTransposeRecovery/article.tex --lean tests/GapImagePullbackTransposeRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagePullbackTransposeRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagePullbackTransposeRecovery "article.tex" "fnv1a64:563b847fda5a448f" with GapImagePullbackTransposeRecovery.vocabulary
