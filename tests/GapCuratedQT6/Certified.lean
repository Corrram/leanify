import GapCuratedQT6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCuratedQT6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCuratedQT6 "article.tex" using GapCuratedQT6.Proofs
