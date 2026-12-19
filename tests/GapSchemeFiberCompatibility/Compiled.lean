import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The selected pairs of points have the same image in the base scheme.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeFiberCompatibility/article.tex --lean tests/GapSchemeFiberCompatibility/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeFiberCompatibility.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeFiberCompatibility "article.tex" "fnv1a64:7f0bf92d3f203d48" with GapSchemeFiberCompatibility.vocabulary
