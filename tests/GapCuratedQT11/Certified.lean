import GapCuratedQT11.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCuratedQT11.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCuratedQT11 "article.tex" using GapCuratedQT11.Proofs
