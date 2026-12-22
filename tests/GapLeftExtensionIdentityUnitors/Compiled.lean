import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left extension along an identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionIdentityUnitors/article.tex --lean tests/GapLeftExtensionIdentityUnitors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionIdentityUnitors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionIdentityUnitors "article.tex" "fnv1a64:318bbd379b4612ed" with GapLeftExtensionIdentityUnitors.vocabulary
