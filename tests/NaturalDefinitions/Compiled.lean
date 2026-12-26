import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of natural wordings of definitions (docs/writing.md, "Natural wordings"): the kind of the
subject in its formula, a word and its opposite in one sentence, properties of sequences,
relations, descriptions with a condition (`the smallest divisor of $n$ with $d>1$`), letters that
two theorems define, names with marks, and a term that the article defines in a sentence that is
not read. After editing the article, run

    lake exe leanify prepare tests/NaturalDefinitions/article.tex --lean tests/NaturalDefinitions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and five fields. -/
def NaturalDefinitions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "series", "realsets", "realfunctions", "polynomials"]

#leanify_article NaturalDefinitions "article.tex" "fnv1a64:a3b42c1d0667fc4a" with NaturalDefinitions.vocabulary
