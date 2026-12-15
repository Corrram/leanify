import GapCuratedQT7.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCuratedQT7.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCuratedQT7 "article.tex" using GapCuratedQT7.Proofs
