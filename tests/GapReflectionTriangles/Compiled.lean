import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Triangles for reflective and coreflective inclusions.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflectionTriangles/article.tex --lean tests/GapReflectionTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflectionTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflectionTriangles "article.tex" "fnv1a64:6a4e373be38007f7" with GapReflectionTriangles.vocabulary
