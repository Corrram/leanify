import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension of ideals over domains.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdealExtensionProducts/article.tex --lean tests/GapIdealExtensionProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdealExtensionProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdealExtensionProducts "article.tex" "fnv1a64:e59c7abe972d891d" with GapIdealExtensionProducts.vocabulary
