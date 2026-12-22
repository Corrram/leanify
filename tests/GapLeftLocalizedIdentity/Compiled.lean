import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity in the left multiplicative closure induces the identity map.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftLocalizedIdentity/article.tex --lean tests/GapLeftLocalizedIdentity/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftLocalizedIdentity.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftLocalizedIdentity "article.tex" "fnv1a64:16604c5eeaeda27c" with GapLeftLocalizedIdentity.vocabulary
