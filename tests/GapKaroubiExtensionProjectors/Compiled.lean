import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projectors of extended functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiExtensionProjectors/article.tex --lean tests/GapKaroubiExtensionProjectors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiExtensionProjectors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiExtensionProjectors "article.tex" "fnv1a64:ffb1f89b66ead56e" with GapKaroubiExtensionProjectors.vocabulary
