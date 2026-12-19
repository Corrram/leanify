import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting the extension of a sieve morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapSieveExtensionRestriction/article.tex --lean tests/GapSieveExtensionRestriction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSieveExtensionRestriction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSieveExtensionRestriction "article.tex" "fnv1a64:a50cde8a9ae68df7" with GapSieveExtensionRestriction.vocabulary
