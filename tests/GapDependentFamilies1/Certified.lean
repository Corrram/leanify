import GapDependentFamilies1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDependentFamilies1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDependentFamilies1 "article.tex" using GapDependentFamilies1.Proofs
