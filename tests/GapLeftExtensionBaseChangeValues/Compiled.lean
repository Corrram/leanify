import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the base of a left extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionBaseChangeValues/article.tex --lean tests/GapLeftExtensionBaseChangeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionBaseChangeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionBaseChangeValues "article.tex" "fnv1a64:542fac60203ff820" with GapLeftExtensionBaseChangeValues.vocabulary
