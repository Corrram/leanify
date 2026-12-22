import GapCuratedQT9.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCuratedQT9.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCuratedQT9 "article.tex" using GapCuratedQT9.Proofs
