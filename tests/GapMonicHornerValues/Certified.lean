import GapMonicHornerValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonicHornerValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonicHornerValues "article.tex" using GapMonicHornerValues.Proofs
