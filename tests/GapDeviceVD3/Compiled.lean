import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories, homological algebra and schemes that are said through a device (agent VD): functors, biproducts and coproducts of families.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceVD3/article.tex --lean tests/GapDeviceVD3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceVD3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceVD3 "article.tex" "fnv1a64:ef4f5604d501730b" with GapDeviceVD3.vocabulary
