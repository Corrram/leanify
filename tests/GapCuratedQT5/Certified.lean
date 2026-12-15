import GapCuratedQT5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCuratedQT5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCuratedQT5 "article.tex" using GapCuratedQT5.Proofs
