import GapRightKanPointCriterion.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRightKanPointCriterion.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRightKanPointCriterion "article.tex" using GapRightKanPointCriterion.Proofs
