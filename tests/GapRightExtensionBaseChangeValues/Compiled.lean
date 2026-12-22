import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the base of a right extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightExtensionBaseChangeValues/article.tex --lean tests/GapRightExtensionBaseChangeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightExtensionBaseChangeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightExtensionBaseChangeValues "article.tex" "fnv1a64:65c80eeb5b107254" with GapRightExtensionBaseChangeValues.vocabulary
