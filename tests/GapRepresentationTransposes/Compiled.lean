import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Induction and coinduction along a group homomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationTransposes/article.tex --lean tests/GapRepresentationTransposes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationTransposes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationTransposes "article.tex" "fnv1a64:2a4ac6712f3cfb16" with GapRepresentationTransposes.vocabulary
