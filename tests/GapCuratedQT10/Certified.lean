import GapCuratedQT10.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCuratedQT10.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCuratedQT10 "article.tex" using GapCuratedQT10.Proofs
