import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cancelling an identity in a morphism of left extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionIdentityCancellationValues/article.tex --lean tests/GapLeftExtensionIdentityCancellationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionIdentityCancellationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionIdentityCancellationValues "article.tex" "fnv1a64:fb19742f989af81b" with GapLeftExtensionIdentityCancellationValues.vocabulary
