import GapCurriedTensorators.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCurriedTensorators.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCurriedTensorators "article.tex" using GapCurriedTensorators.Proofs
