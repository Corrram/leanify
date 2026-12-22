import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Interval values from truncation triangles.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralTruncationValues/article.tex --lean tests/GapSpectralTruncationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralTruncationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralTruncationValues "article.tex" "fnv1a64:65650de3069b8468" with GapSpectralTruncationValues.vocabulary
