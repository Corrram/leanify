import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity of modifications between lax transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxModificationIdentityValues/article.tex --lean tests/GapLaxModificationIdentityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxModificationIdentityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxModificationIdentityValues "article.tex" "fnv1a64:3870e800ddce4373" with GapLaxModificationIdentityValues.vocabulary
