import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension along maps of commutative rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtensionScalarPseudofunctors/article.tex --lean tests/GapExtensionScalarPseudofunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtensionScalarPseudofunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtensionScalarPseudofunctors "article.tex" "fnv1a64:81bd398b75781629" with GapExtensionScalarPseudofunctors.vocabulary
