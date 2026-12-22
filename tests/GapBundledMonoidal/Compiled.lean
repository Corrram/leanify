import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting braiding compatibility.
Regenerate the pin with

    lake exe leanify prepare tests/GapBundledMonoidal/article.tex --lean tests/GapBundledMonoidal/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBundledMonoidal.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBundledMonoidal "article.tex" "fnv1a64:e983fc3e0fc2c629" with GapBundledMonoidal.vocabulary
