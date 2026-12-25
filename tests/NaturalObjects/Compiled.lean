import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of what a sentence says of its objects: the zero of a vector and of a matrix, the terms of
a sequence, conditions at the end of a statement, signs, functions given with their values,
notations in words, and a proof in a section of its own (docs/writing.md, "Natural wordings",
"Conditions at the end" and "Terms of a sequence"). After editing the article, run

    lake exe leanify prepare tests/NaturalObjects/article.tex --lean tests/NaturalObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and seven fields. -/
def NaturalObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "series", "realsets", "realfunctions", "calculus", "vectors", "matrices"]

#leanify_article NaturalObjects "article.tex" "fnv1a64:31c38b7160666010" with NaturalObjects.vocabulary
