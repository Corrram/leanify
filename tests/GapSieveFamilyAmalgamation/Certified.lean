import GapSieveFamilyAmalgamation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSieveFamilyAmalgamation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSieveFamilyAmalgamation "article.tex" using GapSieveFamilyAmalgamation.Proofs
