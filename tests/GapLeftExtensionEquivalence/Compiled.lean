import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the indexing functor of a left extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionEquivalence/article.tex --lean tests/GapLeftExtensionEquivalence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionEquivalence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionEquivalence "article.tex" "fnv1a64:43f9d1bad0bdfb15" with GapLeftExtensionEquivalence.vocabulary
