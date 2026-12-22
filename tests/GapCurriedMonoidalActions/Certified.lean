import GapCurriedMonoidalActions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCurriedMonoidalActions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCurriedMonoidalActions "article.tex" using GapCurriedMonoidalActions.Proofs
