import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstructing a subobject representative from its arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubobjectRepresentativeReassembly/article.tex --lean tests/GapSubobjectRepresentativeReassembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubobjectRepresentativeReassembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubobjectRepresentativeReassembly "article.tex" "fnv1a64:153d6cc9e2596581" with GapSubobjectRepresentativeReassembly.vocabulary
