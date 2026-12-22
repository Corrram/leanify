import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting the source of a hom set along a natural isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftHomsetTransportValues/article.tex --lean tests/GapLeftHomsetTransportValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftHomsetTransportValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftHomsetTransportValues "article.tex" "fnv1a64:ea291a69bb7f435c" with GapLeftHomsetTransportValues.vocabulary
