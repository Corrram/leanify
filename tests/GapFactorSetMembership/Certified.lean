import GapFactorSetMembership.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFactorSetMembership.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFactorSetMembership "article.tex" using GapFactorSetMembership.Proofs
