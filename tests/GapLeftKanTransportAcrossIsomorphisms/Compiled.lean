import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting a left Kan extension along an isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftKanTransportAcrossIsomorphisms/article.tex --lean tests/GapLeftKanTransportAcrossIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftKanTransportAcrossIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftKanTransportAcrossIsomorphisms "article.tex" "fnv1a64:687b0486b30616be" with GapLeftKanTransportAcrossIsomorphisms.vocabulary
