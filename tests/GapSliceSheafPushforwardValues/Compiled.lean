import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The pushforward comparison for sheaves on slices.
Regenerate the pin with

    lake exe leanify prepare tests/GapSliceSheafPushforwardValues/article.tex --lean tests/GapSliceSheafPushforwardValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSliceSheafPushforwardValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSliceSheafPushforwardValues "article.tex" "fnv1a64:e16869461bdc77ed" with GapSliceSheafPushforwardValues.vocabulary
