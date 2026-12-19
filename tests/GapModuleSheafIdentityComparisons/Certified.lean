import GapModuleSheafIdentityComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapModuleSheafIdentityComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapModuleSheafIdentityComparisons "article.tex" using GapModuleSheafIdentityComparisons.Proofs
