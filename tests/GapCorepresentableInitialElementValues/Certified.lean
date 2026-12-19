import GapCorepresentableInitialElementValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCorepresentableInitialElementValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCorepresentableInitialElementValues "article.tex" using GapCorepresentableInitialElementValues.Proofs
