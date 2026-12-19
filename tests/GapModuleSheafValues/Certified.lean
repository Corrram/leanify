import GapModuleSheafValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapModuleSheafValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapModuleSheafValues "article.tex" using GapModuleSheafValues.Proofs
