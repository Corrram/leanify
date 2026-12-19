import GapLexicographicSlices.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLexicographicSlices.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLexicographicSlices "article.tex" using GapLexicographicSlices.Proofs
