import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Affine diagrams over a base.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelativeAffineDiagrams/article.tex --lean tests/GapRelativeAffineDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelativeAffineDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelativeAffineDiagrams "article.tex" "fnv1a64:9ac4f12e83508bb7" with GapRelativeAffineDiagrams.vocabulary
