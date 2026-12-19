import GapIndexedWords.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIndexedWords.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIndexedWords "article.tex" using GapIndexedWords.Proofs
