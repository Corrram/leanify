import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Light profinite spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapLightProfiniteRepresentations/article.tex --lean tests/GapLightProfiniteRepresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLightProfiniteRepresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLightProfiniteRepresentations "article.tex" "fnv1a64:dd148b4213658897" with GapLightProfiniteRepresentations.vocabulary
