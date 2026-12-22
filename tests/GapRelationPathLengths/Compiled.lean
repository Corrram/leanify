import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Paths along a relation.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelationPathLengths/article.tex --lean tests/GapRelationPathLengths/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelationPathLengths.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelationPathLengths "article.tex" "fnv1a64:ec2ffc0a95bb6f9a" with GapRelationPathLengths.vocabulary
