import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the wordings that no form reads as they stand: `Leanify/Natural.lean` rewrites them in
small steps until a form reads them, and `Leanify/Compose.lean` reads statements made of statements
by the order in which their words bind. The article has an example of each row of the two sections
of docs/writing.md, "Natural wordings" and "Statements made of statements". After editing the
article, run

    lake exe leanify prepare tests/NaturalWordings/article.tex --lean tests/NaturalWordings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and five fields. -/
def NaturalWordings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "series", "realsets", "realfunctions", "polynomials"]

#leanify_article NaturalWordings "article.tex" "fnv1a64:e2b36d060b4ddd19" with NaturalWordings.vocabulary
