import GapCuratedQT2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCuratedQT2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCuratedQT2 "article.tex" using GapCuratedQT2.Proofs
