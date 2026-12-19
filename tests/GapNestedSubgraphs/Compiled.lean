import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction and intersection of subgraphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapNestedSubgraphs/article.tex --lean tests/GapNestedSubgraphs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNestedSubgraphs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNestedSubgraphs "article.tex" "fnv1a64:ff3be53ee338e730" with GapNestedSubgraphs.vocabulary
