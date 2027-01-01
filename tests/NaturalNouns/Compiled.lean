import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of noun phrases with several objects (docs/writing.md, "Indefinites inside other noun
phrases"): what a sentence says is said of the first noun of its subject, words that two nouns can
have are refused, and words about a part of a structure are meant in the part. The findings in
`check.txt` say what to write. After editing the article, run

    lake exe leanify prepare tests/NaturalNouns/article.tex --lean tests/NaturalNouns/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and six fields. -/
def NaturalNouns.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "realsets", "polynomials", "graphs", "randomvariables", "types"]

#leanify_article NaturalNouns "article.tex" "fnv1a64:17c459872058c816" with NaturalNouns.vocabulary
