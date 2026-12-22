import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): SubfieldIntersectionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubfieldIntersectionAssembly/article.tex --lean tests/GapSubfieldIntersectionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubfieldIntersectionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubfieldIntersectionAssembly "article.tex" "fnv1a64:bd06eb2567ae4a74" with GapSubfieldIntersectionAssembly.vocabulary
