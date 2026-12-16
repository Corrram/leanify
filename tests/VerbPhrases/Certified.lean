import VerbPhrases.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `VerbPhrases.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify VerbPhrases "article.tex" using VerbPhrases.Proofs
