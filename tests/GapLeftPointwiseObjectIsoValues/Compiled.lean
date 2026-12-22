import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of a pointwise left Kan extension along an object isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftPointwiseObjectIsoValues/article.tex --lean tests/GapLeftPointwiseObjectIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftPointwiseObjectIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftPointwiseObjectIsoValues "article.tex" "fnv1a64:479c00446c6576ba" with GapLeftPointwiseObjectIsoValues.vocabulary
