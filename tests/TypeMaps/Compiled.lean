import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the field `types`, continued: maps between two types that the article binds (`$f\colon X\to Y$`), sets given by their elements, normed and inner product spaces over the real numbers, and ordered sets. After editing the article, run

    lake exe leanify prepare tests/TypeMaps/article.tex --lean tests/TypeMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TypeMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TypeMaps "article.tex" "fnv1a64:ed42184c61aac866" with TypeMaps.vocabulary
