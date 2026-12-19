import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport between isomorphic right extensions at a point.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightPointwiseExtensionIsoValues/article.tex --lean tests/GapRightPointwiseExtensionIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightPointwiseExtensionIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightPointwiseExtensionIsoValues "article.tex" "fnv1a64:641dee0adc213271" with GapRightPointwiseExtensionIsoValues.vocabulary
