import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Subgroup and submonoid joins from closure.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeneratedSubstructureJoins/article.tex --lean tests/GapGeneratedSubstructureJoins/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeneratedSubstructureJoins.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeneratedSubstructureJoins "article.tex" "fnv1a64:2eb8ff60eccdc2d7" with GapGeneratedSubstructureJoins.vocabulary
