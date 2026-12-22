import GapCuratedQT1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCuratedQT1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCuratedQT1 "article.tex" using GapCuratedQT1.Proofs
