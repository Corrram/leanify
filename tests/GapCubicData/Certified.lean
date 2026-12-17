import GapCubicData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCubicData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCubicData "article.tex" using GapCubicData.Proofs
