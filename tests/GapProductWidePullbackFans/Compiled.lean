import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Wide pullbacks over terminal objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductWidePullbackFans/article.tex --lean tests/GapProductWidePullbackFans/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductWidePullbackFans.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductWidePullbackFans "article.tex" "fnv1a64:9625756e724ffb5b" with GapProductWidePullbackFans.vocabulary
