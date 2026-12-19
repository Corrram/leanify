import GapKanLiftUniversalArrowValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapKanLiftUniversalArrowValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapKanLiftUniversalArrowValues "article.tex" using GapKanLiftUniversalArrowValues.Proofs
