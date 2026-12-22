import GapPointedAlphabetData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPointedAlphabetData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPointedAlphabetData "article.tex" using GapPointedAlphabetData.Proofs
