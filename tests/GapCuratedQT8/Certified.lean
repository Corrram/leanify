import GapCuratedQT8.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCuratedQT8.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCuratedQT8 "article.tex" using GapCuratedQT8.Proofs
