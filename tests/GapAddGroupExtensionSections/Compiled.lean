import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections of group extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddGroupExtensionSections/article.tex --lean tests/GapAddGroupExtensionSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddGroupExtensionSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddGroupExtensionSections "article.tex" "fnv1a64:e925e36b46f8870d" with GapAddGroupExtensionSections.vocabulary
