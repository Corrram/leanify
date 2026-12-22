import GapCuratedQT12.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCuratedQT12.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCuratedQT12 "article.tex" using GapCuratedQT12.Proofs
