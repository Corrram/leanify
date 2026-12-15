import GapCuratedQT4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCuratedQT4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCuratedQT4 "article.tex" using GapCuratedQT4.Proofs
