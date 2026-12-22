import GapOppositeTwoCellunopValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOppositeTwoCellunopValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOppositeTwoCellunopValues "article.tex" using GapOppositeTwoCellunopValues.Proofs
