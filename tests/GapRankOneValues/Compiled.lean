import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Discrete generators and norms from rank one valuations.
Regenerate the pin with

    lake exe leanify prepare tests/GapRankOneValues/article.tex --lean tests/GapRankOneValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRankOneValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRankOneValues "article.tex" "fnv1a64:588b48e2a638323d" with GapRankOneValues.vocabulary
