import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tautological presentations and their solutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapTautologicalModuleSolutions/article.tex --lean tests/GapTautologicalModuleSolutions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTautologicalModuleSolutions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTautologicalModuleSolutions "article.tex" "fnv1a64:ea29a635c4d7a920" with GapTautologicalModuleSolutions.vocabulary
