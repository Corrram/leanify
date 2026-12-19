import GapModuleSheafForgetfulComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapModuleSheafForgetfulComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapModuleSheafForgetfulComparisons "article.tex" using GapModuleSheafForgetfulComparisons.Proofs
